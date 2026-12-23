"""dimension_ab.py: dimension tests A (colouring) and B (order encoding) for finite posets.

Poset = strict order relation lt[x][y] (bool matrix), assumed transitive and irreflexive.

Test A (dim_le_cegar): dim(P) <= k iff the critical pairs of P can be k-coloured so that
each colour class is reversible, i.e. P plus the reversals b<a of the class is acyclic
(Trotter). Lazy SAT: colour variables, a found alternating cycle forbids its pairs from
sharing one colour. UNSAT is sound because every realizer gives such a colouring; a SAT
answer is turned into k linear extensions and checked by check_realizer, which reads
only lt and the orders.

Test B (dim_le_order): k linear orders as pairwise variables with transitivity on all
triples, every critical pair (a,b) must have b before a in some order. Independent of
test A except for the definition of a critical pair; UNSAT is sound because a realizer
reverses every incomparable pair, critical ones included.
"""
import itertools
from collections import deque
from pysat.solvers import Solver


# ---------- posets ----------
def interval_poset(I):
    """closed intervals (l,r): x<y iff r_x < l_y"""
    n = len(I)
    return [[I[a][1] < I[b][0] for b in range(n)] for a in range(n)]


def is_strict_order(lt):
    n = len(lt)
    for x in range(n):
        if lt[x][x]:
            return False
        for y in range(n):
            if lt[x][y] and lt[y][x]:
                return False
            if lt[x][y]:
                for z in range(n):
                    if lt[y][z] and not lt[x][z]:
                        return False
    return True


def standard_example(m):
    """S_m: a_i < b_j iff i != j; elements a_0..a_{m-1}, b_0..b_{m-1}"""
    n = 2 * m
    lt = [[False] * n for _ in range(n)]
    for i in range(m):
        for j in range(m):
            if i != j:
                lt[i][m + j] = True
    return lt


def sub(lt, keep):
    return [[lt[a][b] for b in keep] for a in keep]


def remove_twins(lt):
    n = len(lt)
    seen, keep = set(), []
    for a in range(n):
        key = (tuple(lt[b][a] for b in range(n)), tuple(lt[a][b] for b in range(n)))
        if key not in seen:
            seen.add(key)
            keep.append(a)
    return keep


def critical_pairs(lt):
    """(a,b): a||b, D(a) subset D(b), U(b) subset U(a); a realizer needs b<a in some L"""
    n = len(lt)
    up = [sum(1 << y for y in range(n) if lt[x][y]) for x in range(n)]
    dn = [sum(1 << y for y in range(n) if lt[y][x]) for x in range(n)]
    cp = []
    for a in range(n):
        for b in range(n):
            if a == b or lt[a][b] or lt[b][a]:
                continue
            if dn[a] & ~dn[b] == 0 and up[b] & ~up[a] == 0:
                cp.append((a, b))
    return cp


def max_m_plus_1(lt):
    """largest m such that P has an induced m+1 (chain of m incomparable to a point)"""
    n = len(lt)
    # topological order by number of predecessors
    order = sorted(range(n), key=lambda x: sum(lt[z][x] for z in range(n)))
    best_m = 0
    for y in range(n):
        inc = [x for x in order if x != y and not lt[x][y] and not lt[y][x]]
        h = {}
        for x in inc:
            h[x] = 1 + max([h[z] for z in h if lt[z][x]] or [0])
        if h:
            best_m = max(best_m, max(h.values()))
    return best_m


# ---------- realizer check ----------
def check_realizer(lt, orders):
    """orders: list of permutations (lists of elements bottom to top). True iff each is a
    linear extension of lt and their intersection is exactly lt."""
    n = len(lt)
    pos = []
    for L in orders:
        if sorted(L) != list(range(n)):
            return False
        p = [0] * n
        for i, x in enumerate(L):
            p[x] = i
        pos.append(p)
    for x in range(n):
        for y in range(n):
            if x == y:
                continue
            allb = all(p[x] < p[y] for p in pos)
            if allb != lt[x][y]:
                return False
    return True


def topo_with_reversals(lt, rev):
    """linear extension of lt + {b<a for (a,b) in rev}; None if cyclic"""
    n = len(lt)
    adj = [[y for y in range(n) if lt[x][y]] for x in range(n)]
    for a, b in rev:
        adj[b].append(a)
    indeg = [0] * n
    for x in range(n):
        for y in adj[x]:
            indeg[y] += 1
    q = deque(sorted(x for x in range(n) if indeg[x] == 0))
    out = []
    while q:
        x = q.popleft()
        out.append(x)
        for y in adj[x]:
            indeg[y] -= 1
            if indeg[y] == 0:
                q.append(y)
    return out if len(out) == n else None


# ---------- test A: CEGAR colouring of critical pairs ----------
def _short_cycle(lt, pairs):
    """shortest alternating cycle among pairs (a_i,b_i): a_i <= b_{i+1} cyclically.
    returns list of pair indices or None."""
    m = len(pairs)
    succ = [[j for j in range(m) if pairs[i][0] == pairs[j][1] or lt[pairs[i][0]][pairs[j][1]]] for i in range(m)]
    best = None
    tried = 0
    for s in range(m):
        # BFS from s back to s
        prev = {s: None}
        dq = deque([s])
        found = None
        while dq and found is None:
            u = dq.popleft()
            for v in succ[u]:
                if v == s:
                    found = u
                    break
                if v not in prev:
                    prev[v] = u
                    dq.append(v)
        if found is not None:
            cyc = []
            u = found
            while u is not None:
                cyc.append(u)
                u = prev[u]
            cyc.reverse()  # now s -> ... -> found -> s in edge direction
            if best is None or len(cyc) < len(best):
                best = cyc
                if len(best) <= 2:
                    break
            tried += 1
            if tried >= 12:
                break
    return best


def dim_le_cegar(lt, k, solver="cadical195", return_cycles=False, max_iter=10**6):
    n = len(lt)
    cp = critical_pairs(lt)
    if not cp:
        res = True
        orders = [topo_with_reversals(lt, [])] * max(k, 1)
        return (res, orders, []) if return_cycles else (res, orders)
    m = len(cp)
    var = lambda i, c: i * k + c + 1
    s = Solver(name=solver)
    for i in range(m):
        s.add_clause([var(i, c) for c in range(k)])
    s.add_clause([var(0, 0)])  # symmetry: first pair gets colour 0
    # cheap preload: 2-cycles (pairs (a,b),(c,d) with a<=d and c<=b)
    cycles = []
    for i in range(m):
        for j in range(i + 1, m):
            (a, b), (c, d) = cp[i], cp[j]
            if (a == d or lt[a][d]) and (c == b or lt[c][b]):
                cycles.append([i, j])
                for col in range(k):
                    s.add_clause([-var(i, col), -var(j, col)])
    it = 0
    while True:
        it += 1
        if it > max_iter:
            raise RuntimeError("iteration cap")
        if not s.solve():
            s.delete()
            return (False, None, cycles) if return_cycles else (False, None)
        model = set(l for l in s.get_model() if l > 0)
        col = [next(c for c in range(k) if var(i, c) in model) for i in range(m)]
        orders = []
        added = False
        for c in range(k):
            cls = [i for i in range(m) if col[i] == c]
            L = topo_with_reversals(lt, [cp[i] for i in cls])
            if L is None:
                cyc = _short_cycle(lt, [cp[i] for i in cls])
                cyc = [cls[t] for t in cyc]
                # independent check: a genuine alternating cycle a_i <= b_{i+1} of incomparable pairs
                for t in range(len(cyc)):
                    a0, b0 = cp[cyc[t]]
                    assert not lt[a0][b0] and not lt[b0][a0]
                    nb = cp[cyc[(t + 1) % len(cyc)]][1]
                    assert a0 == nb or lt[a0][nb]
                cycles.append(cyc)
                for cc in range(k):
                    s.add_clause([-var(i, cc) for i in cyc])
                added = True
            else:
                orders.append(L)
        if not added:
            s.delete()
            if not check_realizer(lt, orders):
                raise AssertionError("realizer check failed")
            return (True, orders, cycles) if return_cycles else (True, orders)


# ---------- test B: pairwise order variables ----------
def dim_le_order(lt, k, solver="glucose4"):
    n = len(lt)
    var = {}

    def v(i, x, y):
        if x < y:
            key = (i, x, y)
            if key not in var:
                var[key] = len(var) + 1
            return var[key]
        return -v(i, y, x)

    cl = []
    for x in range(n):
        for y in range(n):
            if lt[x][y]:
                for i in range(k):
                    cl.append([v(i, x, y)])
    for i in range(k):
        for a, b, c in itertools.permutations(range(n), 3):
            if a < b and a < c:  # each 3-set, both cyclic orientations
                cl.append([-v(i, a, b), -v(i, b, c), -v(i, c, a)])
    cp = critical_pairs(lt)
    for a, b in cp:
        cl.append([v(i, b, a) for i in range(k)])
    with Solver(name=solver, bootstrap_with=cl) as s:
        if not s.solve():
            return False, None
        model = set(l for l in s.get_model() if l > 0)
    orders = []
    for i in range(k):
        def before(x, y):
            return (var[(i, x, y)] in model) if x < y else (var[(i, y, x)] not in model)
        rank = sorted(range(n), key=lambda x: sum(before(y, x) for y in range(n) if y != x))
        orders.append(rank)
    if not check_realizer(lt, orders):
        raise AssertionError("realizer check failed (B)")
    return True, orders


def dimension(lt, test=dim_le_cegar, kmax=8):
    n = len(lt)
    if n == 0:
        return 0
    if all(lt[x][y] or lt[y][x] or x == y for x in range(n) for y in range(n)):
        return 1
    for k in range(2, kmax + 1):
        if test(lt, k)[0]:
            return k
    return None
