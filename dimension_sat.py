# dimension_sat.py: order dimension of posets, written from the definitions (colouring test).
# dim <= d test: d-colour the critical pairs so that no colour class contains an
# alternating cycle (SAT, cycles added lazily, each verified); on SAT build d linear
# extensions and verify them as a realizer on every incomparable pair.
import sys, itertools, time, json
from collections import deque
import os
from pysat.solvers import Solver
SOLVER = os.environ.get('DIM_SOLVER', 'cadical153')


def read_intervals(path):
    # one closed interval per line, "left right"; lines starting with # are comments
    out = []
    for line in open(path):
        line = line.strip()
        if line and not line.startswith('#'):
            a, b = line.split()
            out.append((int(a), int(b)))
    return out


class Poset:
    def __init__(self, n, less):
        # less[x][y] True iff x < y ; must be a strict partial order
        self.n = n
        self.lt = less
        for x in range(n):
            assert not less[x][x]
            for y in range(n):
                if less[x][y]:
                    assert not less[y][x]
                    for z in range(n):
                        if less[y][z]:
                            assert less[x][z], "not transitive"

    def le(self, x, y):
        return x == y or self.lt[x][y]

    def inc(self, x, y):
        return x != y and not self.lt[x][y] and not self.lt[y][x]

    def critical_pairs(self):
        # (a,b) critical: a||b, D(a) subset D(b), U(b) subset U(a). Reversal means b placed below a.
        n = self.n
        D = [frozenset(z for z in range(n) if self.lt[z][x]) for x in range(n)]
        U = [frozenset(z for z in range(n) if self.lt[x][z]) for x in range(n)]
        cps = []
        for a in range(n):
            for b in range(n):
                if self.inc(a, b) and D[a] <= D[b] and U[b] <= U[a]:
                    cps.append((a, b))
        return cps


def interval_poset(ivs):
    n = len(ivs)
    lt = [[ivs[x][1] < ivs[y][0] for y in range(n)] for x in range(n)]
    return Poset(n, lt)


def standard_example(k):
    # a_i = i, b_i = k+i ; a_i < b_j iff i != j
    n = 2 * k
    lt = [[False] * n for _ in range(n)]
    for i in range(k):
        for j in range(k):
            if i != j:
                lt[i][k + j] = True
    return Poset(n, lt)


def is_alternating_cycle(P, cyc):
    m = len(cyc)
    for (a, b) in cyc:
        if not P.inc(a, b):
            return False
    for j in range(m):
        a = cyc[j][0]
        b = cyc[(j + 1) % m][1]
        if not P.le(a, b):
            return False
    return True


def find_alt_cycle(P, pairs):
    # digraph on pairs: i -> j iff a_i <= b_j. A directed cycle = alternating cycle.
    m = len(pairs)
    adj = [[j for j in range(m) if P.le(pairs[i][0], pairs[j][1])] for i in range(m)]
    best = None
    for s in range(m):
        # shortest cycle through s by BFS
        par = {s: None}
        dq = deque([s])
        found = None
        while dq and found is None:
            u = dq.popleft()
            for v in adj[u]:
                if v == s:
                    found = u
                    break
                if v not in par:
                    par[v] = u
                    dq.append(v)
        if found is not None:
            path = []
            u = found
            while u is not None:
                path.append(u)
                u = par[u]
            path.reverse()
            if best is None or len(path) < len(best):
                best = path
                if len(best) <= 2:
                    break
    if best is None:
        return None
    return [pairs[i] for i in best]


def linear_extension(P, rev):
    # topological sort of P plus edges b<a for (a,b) in rev; None if cyclic
    n = P.n
    succ = [[y for y in range(n) if P.lt[x][y]] for x in range(n)]
    for (a, b) in rev:
        succ[b].append(a)
    indeg = [0] * n
    for x in range(n):
        for y in succ[x]:
            indeg[y] += 1
    q = deque([x for x in range(n) if indeg[x] == 0])
    out = []
    while q:
        x = q.popleft()
        out.append(x)
        for y in succ[x]:
            indeg[y] -= 1
            if indeg[y] == 0:
                q.append(y)
    return out if len(out) == n else None


def verify_realizer(P, Ls):
    n = P.n
    pos = []
    for L in Ls:
        if sorted(L) != list(range(n)):
            return False
        p = [0] * n
        for i, x in enumerate(L):
            p[x] = i
        pos.append(p)
        for x in range(n):
            for y in range(n):
                if P.lt[x][y] and not p[x] < p[y]:
                    return False
    for x in range(n):
        for y in range(n):
            if P.inc(x, y):
                if not any(p[y] < p[x] for p in pos):
                    return False
    return True


def dim_at_most(P, d, verbose=False, maxiter=100000):
    """Returns (True, realizer) or (False, ncycles). Exact."""
    cps = P.critical_pairs()
    if not cps:
        L = linear_extension(P, [])
        assert verify_realizer(P, [L])
        return True, [L]
    m = len(cps)
    var = lambda i, c: i * d + c + 1
    S = Solver(name=SOLVER)
    for i in range(m):
        S.add_clause([var(i, c) for c in range(d)])
    S.add_clause([var(0, 0)])  # symmetry: colour of pair 0
    idx = {p: i for i, p in enumerate(cps)}
    # all alternating 2-cycles up front (and 1-cycles cannot exist)
    n2 = 0
    for i in range(m):
        a1, b1 = cps[i]
        for j in range(i + 1, m):
            a2, b2 = cps[j]
            if P.le(a1, b2) and P.le(a2, b1):
                cyc = [cps[i], cps[j]]
                assert is_alternating_cycle(P, cyc)
                for c in range(d):
                    S.add_clause([-var(i, c), -var(j, c)])
                n2 += 1
    ncyc = n2
    it = 0
    while True:
        it += 1
        if it > maxiter:
            raise RuntimeError("maxiter")
        if not S.solve():
            S.delete()
            return False, ncyc
        model = set(l for l in S.get_model() if l > 0)
        classes = [[] for _ in range(d)]
        for i in range(m):
            for c in range(d):
                if var(i, c) in model:
                    classes[c].append(cps[i])
                    break
        added = 0
        for c in range(d):
            cyc = find_alt_cycle(P, classes[c])
            if cyc is not None:
                assert is_alternating_cycle(P, cyc), cyc
                ids = [idx[p] for p in cyc]
                for cc in range(d):
                    S.add_clause([-var(i, cc) for i in ids])
                added += 1
        ncyc += added
        if added == 0:
            Ls = [linear_extension(P, classes[c]) for c in range(d)]
            assert all(L is not None for L in Ls)
            ok = verify_realizer(P, Ls)
            assert ok, "realizer verification failed"
            S.delete()
            return True, Ls
        if verbose and it % 50 == 0:
            print("  iter", it, "cycles", ncyc, flush=True)


def dimension(P, lo=1, hi=None):
    d = lo
    while True:
        ok, _ = dim_at_most(P, d)
        if ok:
            return d
        d += 1


def has_4plus1(P):
    n = P.n
    # chain of 4 plus a point incomparable to all of them
    for z in range(n):
        others = [x for x in range(n) if P.inc(z, x)]
        # longest chain among others >= 4 ?
        others.sort(key=lambda x: sum(P.lt[y][x] for y in range(n)))
        L = {}
        for x in others:
            L[x] = 1 + max([L[y] for y in others if P.lt[y][x] and y in L] or [0])
            if L[x] >= 4:
                return True
    return False
