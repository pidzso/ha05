"""grid_certificate.py: certificate for the grid G(N,{p,p+2}) (default N = 10p+9), written separately
from certificate.py and the dimension programs.
 (1) lower bound dim >= 4: vertices = incomparable pairs (a,b) that are critical (only
     incomparability is needed for soundness), edges = alternating 2-cycles {(a,b),(c,d)} with
     a <= d and c <= b, built through the middle element and cross-checked against all pairs
     when the pair count is <= 3000. CNF: one 'some colour' clause per vertex, one 'not both
     colour c' clause per edge and colour. Solved by Glucose 4 with a DRUP proof; writes
     <out>.cnf, <out>-pairs.txt (vertex i = CNF variables 3i+1..3i+3, as two intervals) and
     <out>.drup for a proof checker.
 (2) upper bound dim <= 4: a realizer of size 4 from a SAT model over pairwise order variables
     (n <= 100) or from test A of dimension_ab.py (n > 100), checked by this file's own realizer
     check; writes <out>-realizer.txt.
 (3) representation with small length ratio: LP (HiGHS, scipy) minimising the length ratio with
     gap eps, in floating point, rounded to rationals; the order of the rational intervals is
     recomputed exactly and compared; writes <out>-rep.txt (lines 'grid interval l r').
Exit code 1 if the graph is 3-colourable (no lower bound), the realizer check fails or no exact
rational representation is recovered.
Usage: python grid_certificate.py p [N] [--out PREFIX] [--no-lp] [--no-real] [--eps 1/100000]
       (default PREFIX certificates/grid<N>)"""
import sys, os, time, itertools
from fractions import Fraction
from pysat.solvers import Solver


def grid(p, N):
    return [(a, a + l) for l in (p, p + 2) for a in range(0, N - l + 1)]


def order(I):
    n = len(I)
    return [[I[x][1] < I[y][0] for y in range(n)] for x in range(n)]


def critical(lt):
    n = len(lt)
    D = [frozenset(z for z in range(n) if lt[z][x]) for x in range(n)]
    U = [frozenset(z for z in range(n) if lt[x][z]) for x in range(n)]
    return [(a, b) for a in range(n) for b in range(n)
            if a != b and not lt[a][b] and not lt[b][a] and D[a] <= D[b] and U[b] <= U[a]]


def le(lt, x, y):
    return x == y or lt[x][y]


def g2_edges(lt, cp):
    n = len(lt)
    inn = [[] for _ in range(n)]; out = [[] for _ in range(n)]
    for i, (a, b) in enumerate(cp):
        out[a].append(i); inn[b].append(i)
    E = set()
    for m in range(n):
        for i in inn[m]:
            c = cp[i][0]
            for j in out[m]:
                b = cp[j][1]
                if le(lt, c, b):
                    E.add((min(i, j), max(i, j)))
    return sorted(E)


def g2_edges_allpairs(lt, cp):
    m = len(cp)
    return sorted((i, j) for i in range(m) for j in range(i + 1, m)
                  if le(lt, cp[i][0], cp[j][1]) and le(lt, cp[j][0], cp[i][1]))


def cnf(m, E, k=3):
    v = lambda i, c: i * k + c + 1
    cl = [[v(i, c) for c in range(k)] for i in range(m)]
    cl += [[-v(i, c), -v(j, c)] for i, j in E for c in range(k)]
    return m * k, cl


def realizer(lt, k):
    """pairwise variables y[x][z] (x before z in order r); transitivity; extension; each
    incomparable pair reversed in some order. Returns k permutations or None."""
    n = len(lt)
    var = {}
    def V(r, x, z):  # x before z in order r
        if x < z:
            return var.setdefault((r, x, z), len(var) + 1)
        return -V(r, z, x)
    cls = []
    for r in range(k):
        for x in range(n):
            for z in range(n):
                if lt[x][z]:
                    cls.append([V(r, x, z)])
        for x, y, z in itertools.permutations(range(n), 3):
            if x < y and x < z:
                cls.append([-V(r, x, y), -V(r, y, z), V(r, x, z)])
                cls.append([V(r, x, y), V(r, y, z), -V(r, x, z)])
    for x in range(n):
        for z in range(n):
            if x != z and not lt[x][z] and not lt[z][x]:
                cls.append([V(r, z, x) for r in range(k)])
    with Solver(name="cadical195", bootstrap_with=cls) as s:
        if not s.solve():
            return None
        mod = set(l for l in s.get_model() if l > 0)
    orders = []
    for r in range(k):
        before = lambda x, z: (V(r, x, z) in mod) if V(r, x, z) > 0 else (-V(r, x, z) not in mod)
        pos = {x: sum(1 for z in range(n) if z != x and before(z, x)) for x in range(n)}
        orders.append(sorted(range(n), key=lambda x: pos[x]))
    return orders


def check_realizer(lt, orders):
    n = len(lt)
    pos = [{x: i for i, x in enumerate(L)} for L in orders]
    for L, P in zip(orders, pos):
        if sorted(L) != list(range(n)):
            return False
        for x in range(n):
            for z in range(n):
                if lt[x][z] and not P[x] < P[z]:
                    return False
    for x in range(n):
        for z in range(n):
            if x != z and not lt[x][z] and not lt[z][x]:
                if not any(P[z] < P[x] for P in pos):
                    return False
    return True


def lp_ratio(lt, eps):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix
    n = len(lt); rows = []; b = []
    for x in range(n):
        rows.append({x: 1, n + x: -1}); b.append(-1)
        rows.append({n + x: 1, x: -1, 2 * n: -1}); b.append(0)
    for x in range(n):
        for y in range(n):
            if lt[x][y]:
                rows.append({n + x: 1, y: -1}); b.append(-eps)
            elif x < y and not lt[y][x]:
                rows.append({y: 1, n + x: -1}); b.append(0)
                rows.append({x: 1, n + y: -1}); b.append(0)
    A = lil_matrix((len(rows), 2 * n + 1))
    for i, row in enumerate(rows):
        for j, v in row.items():
            A[i, j] = v
    c = np.zeros(2 * n + 1); c[2 * n] = 1
    res = linprog(c, A_ub=A.tocsr(), b_ub=np.array(b), bounds=[(0, None)] * (2 * n) + [(1, None)], method="highs")
    assert res.status == 0
    return res.x[:n], res.x[n:2 * n], res.x[2 * n]


if __name__ == "__main__":
    p = int(sys.argv[1])
    N = int(sys.argv[2]) if len(sys.argv) > 2 and sys.argv[2].isdigit() else 10 * p + 9
    eps = Fraction(sys.argv[sys.argv.index("--eps") + 1]) if "--eps" in sys.argv else Fraction(1, 10**5)
    out = sys.argv[sys.argv.index("--out") + 1] if "--out" in sys.argv else os.path.join("certificates", f"grid{N}")
    failed = False
    t0 = time.time()
    I = grid(p, N); lt = order(I); n = len(I)
    cp = critical(lt)
    E = g2_edges(lt, cp)
    if len(cp) <= 3000:
        assert E == g2_edges_allpairs(lt, cp), "edge lists differ"
    for i, j in E:  # each edge is a genuine alternating 2-cycle of incomparable pairs
        (a, b), (c, d) = cp[i], cp[j]
        assert le(lt, a, d) and le(lt, c, b)
    nv, cl = cnf(len(cp), E)
    with open(out + ".cnf", "w") as f:
        f.write(f"p cnf {nv} {len(cl)}\n")
        for c in cl:
            f.write(" ".join(map(str, c)) + " 0\n")
    with open(out + "-pairs.txt", "w") as f:
        f.write(f"# vertex i (CNF variables 3i+1..3i+3) = incomparable pair (a,b) of G({N},{{{p},{p+2}}}), as intervals\n")
        for a, b in cp:
            f.write(f"{I[a][0]} {I[a][1]} {I[b][0]} {I[b][1]}\n")
    t1 = time.time()
    with Solver(name="glucose4", bootstrap_with=cl, with_proof=True) as s:
        sat = s.solve()
        proof = s.get_proof()  # read also after a satisfiable run: PySAT's Glucose 4 otherwise crashes at exit
        proof = proof if not sat else []
    with open(out + ".drup", "w") as f:
        for line in proof:
            f.write(line + "\n")
    msg = f"p={p} N={N} n={n} cp={len(cp)} G2 edges={len(E)} CNF vars={nv} clauses={len(cl)}: G2 3-colourable {sat}, DRUP lines {len(proof)} (Glucose4 {time.time()-t1:.1f}s)"
    print(msg, flush=True)
    failed = failed or bool(sat)
    if "--no-real" not in sys.argv:
        t2 = time.time()
        if n <= 100:
            R = realizer(lt, 4)
        else:  # finder: test A of dimension_ab.py; the check below is this file's own
            import dimension_ab as Cm
            ok4, R = Cm.dim_le_cegar(lt, 4)
            R = R if ok4 else None
        ok = R is not None and check_realizer(lt, R)
        failed = failed or not ok
        with open(out + "-realizer.txt", "w") as f:
            f.write(f"# 4 linear extensions of G({N},{{{p},{p+2}}}), elements as intervals, bottom to top\n")
            for L in R or []:
                f.write(str([I[x] for x in L]) + "\n")
        print(f"  4-realizer found and checked: {ok} ({time.time()-t2:.1f}s)", flush=True)
    if "--no-lp" not in sys.argv:
        t3 = time.time()
        L, R_, tt = lp_ratio(lt, float(eps))
        best = None
        for den in (10**6, 10**7, 10**8, 10**9):
            J = [(Fraction(round(l * den), den), Fraction(round(r * den), den)) for l, r in zip(L, R_)]
            if order(J) == lt:
                lens = [r - l for l, r in J]
                best = (max(lens) / min(lens), den, J); break
        if best:
            with open(out + "-rep.txt", "w") as f:
                f.write(f"# exact rational representation of G({N},{{{p},{p+2}}}): grid interval -> (l, r); ratio {best[0]}\n")
                for g, (l, r) in zip(I, best[2]):
                    f.write(f"{g} {l} {r}\n")
        failed = failed or not best
        print(f"  LP ratio {tt:.7f}; exact rational rep (den {best[1] if best else None}) ratio {best[0] if best else None}"
              f" = {float(best[0]) if best else float('nan'):.7f}; 1+6/(7p+8) = {1+6/(7*p+8):.7f} ({time.time()-t3:.1f}s)", flush=True)
    print(f"  total {time.time()-t0:.1f}s")
    sys.exit(1 if failed else 0)
