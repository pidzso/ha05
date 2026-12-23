# reference_dim.py: a separately written dimension test (colouring test, numpy), written from the definitions.
# dim P <= d  iff  the critical pairs can be d-coloured with no monochromatic alternating cycle.
# SAT over pair-colour variables, alternating cycles added lazily (each re-checked from the definition);
# a SAT answer is turned into d linear extensions which are checked as a realizer of P.
import numpy as np
from pysat.solvers import Solver


class Poset:
    def __init__(self, n, less):
        self.n = n
        self.lt = np.array(less, dtype=bool)
        assert not (self.lt & self.lt.T).any()
        # transitivity check
        lt = self.lt.astype(np.int32)
        assert not (((lt @ lt) > 0) & ~self.lt).any(), "not transitive"
        self.le = self.lt | np.eye(n, dtype=bool)

    def inc(self, x, y):
        return x != y and not self.lt[x, y] and not self.lt[y, x]

    def critical_pairs(self):
        n, lt = self.n, self.lt
        res = []
        for a in range(n):
            for b in range(n):
                if self.inc(a, b):
                    Da, Db = lt[:, a], lt[:, b]
                    Ua, Ub = lt[a, :], lt[b, :]
                    if not (Da & ~Db).any() and not (Ub & ~Ua).any():
                        res.append((a, b))
        return res


def from_intervals(iv):
    n = len(iv)
    less = [[iv[i][1] < iv[j][0] for j in range(n)] for i in range(n)]
    return Poset(n, less)


def is_alt_cycle(P, cyc):
    k = len(cyc)
    if k < 2:
        return False
    for (a, b) in cyc:
        if not P.inc(a, b):
            return False
    return all(P.le[cyc[i][0], cyc[(i + 1) % k][1]] for i in range(k))


def shortest_cycle_through(A, v):
    # A boolean adjacency (m x m); BFS from v, return shortest cycle v -> ... -> v as list of indices
    m = A.shape[0]
    parent = -np.ones(m, dtype=np.int64)
    seen = np.zeros(m, dtype=bool)
    frontier = [v]
    seen_v = False
    while frontier:
        nxt = []
        for u in frontier:
            succ = np.nonzero(A[u])[0]
            if A[u, v]:
                # close cycle
                path = [u]
                while path[-1] != v:
                    path.append(parent[path[-1]])
                return path[::-1]
            for w in succ:
                if not seen[w] and w != v:
                    seen[w] = True
                    parent[w] = u
                    nxt.append(w)
        frontier = nxt
    return None


def cycles_in_class(P, pairs, cls, maxcyc=30):
    if len(cls) < 2:
        return []
    a = np.array([pairs[p][0] for p in cls])
    b = np.array([pairs[p][1] for p in cls])
    A = P.le[np.ix_(a, b)]  # A[i,j]: a_i <= b_j
    np.fill_diagonal(A, False)
    # vertices on cycles: reachability closure by repeated squaring
    R = A.astype(np.float32)
    m = len(cls)
    for _ in range(int(np.ceil(np.log2(m + 1))) + 1):
        R2 = ((R @ R) > 0) | (R > 0)
        R = R2.astype(np.float32)
    oncyc = np.nonzero(np.diag(R) > 0)[0]
    out, seenkeys = [], set()
    for v in oncyc[:maxcyc]:
        c = shortest_cycle_through(A, v)
        if c is None:
            continue
        cyc = [cls[i] for i in c]
        key = frozenset(cyc)
        if key in seenkeys:
            continue
        seenkeys.add(key)
        assert is_alt_cycle(P, [pairs[p] for p in cyc]), "cycle check failed"
        out.append(cyc)
    return out


def topo_extension(P, rev):
    # linear extension of P in which b < a for each (a,b) in rev; None if impossible
    n = P.n
    G = P.lt.copy()
    for (a, b) in rev:
        G[b, a] = True
    indeg = G.sum(axis=0).astype(int)
    order, avail = [], [v for v in range(n) if indeg[v] == 0]
    while avail:
        v = avail.pop()
        order.append(v)
        for w in np.nonzero(G[v])[0]:
            indeg[w] -= 1
            if indeg[w] == 0:
                avail.append(w)
    return order if len(order) == n else None


def check_realizer(P, Ls):
    n = P.n
    pos = []
    for L in Ls:
        if sorted(L) != list(range(n)):
            return False, "not a permutation"
        p = {x: i for i, x in enumerate(L)}
        for x in range(n):
            for y in range(n):
                if P.lt[x, y] and p[x] > p[y]:
                    return False, "not a linear extension (%d<%d)" % (x, y)
        pos.append(p)
    for x in range(n):
        for y in range(n):
            if P.inc(x, y) and not any(p[y] < p[x] for p in pos):
                return False, "pair (%d,%d) not reversed" % (x, y)
    return True, "ok"


def dim_at_most(P, d, solver="cadical153", init2=True, maxiter=100000):
    pairs = P.critical_pairs()
    if not pairs:
        return True, [topo_extension(P, [])]
    m = len(pairs)
    var = lambda p, c: p * d + c + 1
    s = Solver(name=solver)
    for p in range(m):
        s.add_clause([var(p, c) for c in range(d)])
    s.add_clause([var(0, 0)])
    if init2:
        a = np.array([q[0] for q in pairs]); b = np.array([q[1] for q in pairs])
        A = P.le[np.ix_(a, b)]
        M = A & A.T
        for p, q in zip(*np.nonzero(np.triu(M, 1))):
            p, q = int(p), int(q)
            assert is_alt_cycle(P, [pairs[p], pairs[q]])
            for c in range(d):
                s.add_clause([-var(p, c), -var(q, c)])
    it = 0
    while True:
        it += 1
        if not s.solve():
            s.delete()
            return False, None
        model = set(l for l in s.get_model() if l > 0)
        classes = [[p for p in range(m) if var(p, c) in model] for c in range(d)]
        added = 0
        for c in range(d):
            for cyc in cycles_in_class(P, pairs, classes[c]):
                for cc in range(d):
                    s.add_clause([-var(p, cc) for p in cyc])
                added += 1
        if added == 0:
            Ls = [topo_extension(P, [pairs[p] for p in classes[c]]) for c in range(d)]
            assert all(L is not None for L in Ls)
            ok, msg = check_realizer(P, Ls)
            assert ok, msg
            s.delete()
            return True, Ls


def dimension(P, start=1, **kw):
    d = start
    while True:
        ok, Ls = dim_at_most(P, d, **kw)
        if ok:
            return d, Ls
        d += 1


def standard_example(k):
    n = 2 * k
    less = [[False] * n for _ in range(n)]
    for i in range(k):
        for j in range(k):
            if i != j:
                less[i][k + j] = True
    return Poset(n, less)


def grid(N, lams):
    return sorted((a, a + l) for l in lams for a in range(0, N - l + 1))
