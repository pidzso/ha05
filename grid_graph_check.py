# grid_graph_check.py: a separately written construction of the grid G(N,{p,p+2}) (numpy), its critical
# pairs and its graph of alternating 2-cycles, from the definitions of the paper (closed intervals,
# x < y iff r_x < l_y; critical pair = incomparable (a,b) with Dn(a) in Dn(b), Up(b) in Up(a); edge
# (a1,b1)-(a2,b2) iff a1 <= b2 and a2 <= b1). It shares no code with grid_certificate.py.
# Usage: python grid_graph_check.py graph p N [prefix]   -> build the order, critical pairs and 2-cycle graph;
#            with prefix, compare them with <prefix>-pairs.txt and <prefix>.cnf written by grid_certificate.py;
#            then decide 3-colourability of its own graph with CaDiCaL 1.9.5
#        python grid_graph_check.py rep p N repfile      -> exact check of a rational representation (Fractions)
#        python grid_graph_check.py realizer p N file    -> check a realizer file (lists of intervals)
# Exit code 1 if a comparison or check fails (graph: the files differ from the own graph, or the own graph
# is 3-colourable; rep: keys differ
# from the grid, an ordered pair disagrees or l > r; realizer: not linear extensions or a pair not reversed).
import sys, time, ast
from fractions import Fraction as F
import numpy as np


def grid(p, N):
    return [(a, a + l) for l in (p, p + 2) for a in range(0, N - l + 1)]


def order(iv):
    n = len(iv)
    L = np.array([x[0] for x in iv]); R = np.array([x[1] for x in iv])
    lt = R[:, None] < L[None, :]  # lt[x,y]: x<y iff r_x < l_y
    return lt


def critical_pairs(lt):
    n = lt.shape[0]
    inc = ~lt & ~lt.T & ~np.eye(n, dtype=bool)
    dn = lt.T  # dn[x, z]: z < x
    up = lt    # up[x, z]: x < z
    cps = []
    for a in range(n):
        for b in range(n):
            if not inc[a, b]:
                continue
            # Dn(a) subset Dn(b), Up(b) subset Up(a)
            if np.all(~dn[a] | dn[b]) and np.all(~up[b] | up[a]):
                cps.append((a, b))
    return cps, inc


def twins(lt):
    n = lt.shape[0]
    t = 0
    for x in range(n):
        for y in range(x + 1, n):
            if np.array_equal(lt[x], lt[y]) and np.array_equal(lt[:, x], lt[:, y]):
                t += 1
    return t


def edges_2cycles(lt, cps):
    n = lt.shape[0]
    leq = lt | np.eye(n, dtype=bool)
    A = np.array([c[0] for c in cps]); B = np.array([c[1] for c in cps])
    E = []
    for i in range(len(cps)):
        a, b = cps[i]
        m = leq[a, B] & leq[A, b]  # a <= b_j and a_j <= b
        js = np.nonzero(m)[0]
        for j in js:
            if j > i:
                E.append((i, int(j)))
            elif j == i:
                raise SystemExit("self loop?")
    return E


def solve3(nv, E):
    from pysat.solvers import Solver
    s = Solver(name="cadical195")
    v = lambda i, c: 3 * i + c + 1
    for i in range(nv):
        s.add_clause([v(i, 0), v(i, 1), v(i, 2)])
    for (i, j) in E:
        for c in range(3):
            s.add_clause([-v(i, c), -v(j, c)])
    t = time.time()
    r = s.solve()
    return r, time.time() - t, (s.get_model() if r else None)


def cmd_graph(p, N, prefix):
    ok = True
    t0 = time.time()
    iv = grid(p, N)
    idx = {x: k for k, x in enumerate(iv)}
    lt = order(iv)
    cps, inc = critical_pairs(lt)
    E = edges_2cycles(lt, cps)
    print(f"p={p} N={N} n={len(iv)} incomparable(ordered)={int(inc.sum())} critical={len(cps)} twin-pairs={twins(lt)} edges={len(E)} ({time.time()-t0:.1f}s)", flush=True)
    if prefix:
        # vertices of the given files
        cv = []
        for line in open(prefix + "-pairs.txt"):
            if line.startswith("#") or not line.strip():
                continue
            a0, a1, b0, b1 = map(int, line.split())
            cv.append((idx[(a0, a1)], idx[(b0, b1)]))
        mycp = set(cps)
        print(f"file vertices={len(cv)} distinct={len(set(cv))} all critical={all(x in mycp for x in cv)} equal-set={set(cv)==mycp}", flush=True)
        ok = ok and len(cv) == len(set(cv)) and set(cv) == mycp
        # parse cnf
        cedges = set(); pos = 0; bad = 0; nvars = ncl = None; cnt = 0
        with open(prefix + ".cnf") as f:
            for line in f:
                if line.startswith("c"):
                    continue
                if line.startswith("p"):
                    _, _, nvars, ncl = line.split(); nvars = int(nvars); ncl = int(ncl); continue
                lits = list(map(int, line.split()))
                assert lits[-1] == 0; lits = lits[:-1]; cnt += 1
                if len(lits) == 3 and all(l > 0 for l in lits):
                    i = (lits[0] - 1) // 3
                    if sorted(lits) == [3 * i + 1, 3 * i + 2, 3 * i + 3]:
                        pos += 1; continue
                if len(lits) == 2 and lits[0] < 0 and lits[1] < 0:
                    x, y = -lits[0] - 1, -lits[1] - 1
                    if x % 3 == y % 3:
                        i, j = x // 3, y // 3
                        cedges.add((min(i, j), max(i, j)) + (x % 3,)); continue
                bad += 1
        print(f"cnf header vars={nvars} clauses={ncl} read={cnt} ALO-clauses={pos} edge-clauses={len(cedges)} other={bad}", flush=True)
        ok = ok and bad == 0 and cnt == ncl and pos == len(cv)
        # map the edges of the cnf to the own graph
        pos_of = {c: k for k, c in enumerate(cps)}
        myE = set(E)
        ce2 = set(); col = {}
        for (i, j, c) in cedges:
            col.setdefault((i, j), set()).add(c)
        unjust = 0
        for (i, j), cs in col.items():
            a, b = pos_of[cv[i]], pos_of[cv[j]]
            e = (min(a, b), max(a, b))
            ce2.add(e)
            if e not in myE:
                unjust += 1
        allthree = sum(1 for cs in col.values() if cs == {0, 1, 2})
        print(f"file edges={len(ce2)} with all 3 colours={allthree} not alternating 2-cycles in my graph={unjust} my edges missing from cnf={len(myE-ce2)} vars ok={nvars==3*len(cv)}", flush=True)
        ok = ok and unjust == 0 and not (myE - ce2) and allthree == len(ce2) and nvars == 3 * len(cv)
    r, dt, model = solve3(len(cps), E)
    print(f"my graph 3-colourable (CaDiCaL 1.9.5): {r} ({dt:.1f}s); total {time.time()-t0:.1f}s", flush=True)
    return ok and not r


def cmd_rep(p, N, fn):
    iv = grid(p, N)
    rep = {}
    for line in open(fn):
        if line.startswith("#") or not line.strip():
            continue
        head, rest = line.split(")", 1)
        key = tuple(int(x) for x in head.strip(" (").split(","))
        l, r = rest.split()
        rep[key] = (F(l), F(r))
    print(f"rep entries={len(rep)} keys == grid set: {set(rep)==set(iv)}")
    if set(rep) != set(iv):
        return False
    bad = 0
    for x in iv:
        for y in iv:
            if x == y:
                continue
            g = x[1] < y[0]
            q = rep[x][1] < rep[y][0]
            if g != q:
                bad += 1
    lens = [rep[x][1] - rep[x][0] for x in iv]
    lr = all(rep[x][0] <= rep[x][1] for x in iv)
    print(f"pairs disagreeing={bad} min len={min(lens)} max len={max(lens)} = {float(max(lens)):.7f} all l<=r={lr}")
    return bad == 0 and lr


def cmd_realizer(p, N, fn):
    iv = grid(p, N)
    S = set(iv)
    Ls = [ast.literal_eval(l) for l in open(fn) if l.strip().startswith("[")]
    ok = True
    pos = []
    for L in Ls:
        if sorted(L) != sorted(iv) or len(set(L)) != len(iv):
            ok = False; print("not a permutation")
        ps = {x: k for k, x in enumerate(L)}
        pos.append(ps)
        for x in iv:
            for y in iv:
                if x[1] < y[0] and not ps[x] < ps[y]:
                    ok = False
    lin_ok = ok
    unrev = 0
    for x in iv:
        for y in iv:
            if x != y and not (x[1] < y[0]) and not (y[1] < x[0]):
                if not any(ps[y] < ps[x] for ps in pos):
                    unrev += 1
    print(f"realizer size={len(Ls)} all linear extensions={lin_ok} incomparable ordered pairs not reversed={unrev}")
    return lin_ok and unrev == 0


m = sys.argv[1]
if m == "graph":
    res = cmd_graph(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4] if len(sys.argv) > 4 else None)
elif m == "rep":
    res = cmd_rep(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
elif m == "realizer":
    res = cmd_realizer(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
else:
    raise SystemExit("unknown mode")
sys.exit(0 if res else 1)
