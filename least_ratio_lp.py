"""least_ratio_lp.py: a representation with small length ratio of a given interval order.
LP: minimize t s.t. 1 <= r_x - l_x <= t; l_y - r_x >= eps if x<y; r_x - l_y >= 0 and r_y - l_x >= 0
if x||y. Solved in floating point (HiGHS via scipy) for eps given, then the solution is rounded to
rationals (denominator 10^6, 10^7 or 10^8), the length ratio max/min recomputed exactly, and the
represented order compared exactly with P on all pairs. Only the exact rational representation is a
claim; with --out it is written in the format read by representation_check.py.
Exit code 1 if no exact rational representation is recovered.
Usage: python least_ratio_lp.py p q N eps_num/eps_den [--out FILE]   (grid G(N,{p,q}))
       python least_ratio_lp.py file ORDERFILE eps_num/eps_den [--out FILE]
       (ORDERFILE: one closed interval 'left right' per line, '#' comments, as in orders/)"""
import sys, time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
import dimension_ab as C


def least_ratio(lt, eps):
    n = len(lt)
    nv = 2 * n + 1  # l_0..l_{n-1}, r_0..r_{n-1}, t
    rows = []; b = []
    def add(coefs, rhs):  # sum coefs <= rhs
        rows.append(coefs); b.append(rhs)
    for x in range(n):
        add({x: 1, n + x: -1}, -1)          # l - r <= -1
        add({n + x: 1, x: -1, 2 * n: -1}, 0)  # r - l - t <= 0
    for x in range(n):
        for y in range(n):
            if x == y:
                continue
            if lt[x][y]:
                add({n + x: 1, y: -1}, -eps)  # r_x - l_y <= -eps
            elif not lt[y][x] and x < y:
                add({y: 1, n + x: -1}, 0)     # l_y - r_x <= 0
                add({x: 1, n + y: -1}, 0)     # l_x - r_y <= 0
    A = lil_matrix((len(rows), nv))
    for i, row in enumerate(rows):
        for j, v in row.items():
            A[i, j] = v
    c = np.zeros(nv); c[2 * n] = 1
    bounds = [(0, None)] * (2 * n) + [(1, None)]
    res = linprog(c, A_ub=A.tocsr(), b_ub=np.array(b), bounds=bounds, method="highs")
    assert res.status == 0, res.message
    return res.x[:n], res.x[n:2 * n], res.x[2 * n]


def rounded(L, R, den):
    return list(zip([Fraction(round(v * den), den) for v in L], [Fraction(round(v * den), den) for v in R]))


def exact_check(lt, L, R, den):
    I = rounded(L, R, den)
    if C.interval_poset(I) != lt:
        return None
    lens = [r - l for l, r in I]
    return max(lens) / min(lens)


if __name__ == "__main__":
    out = sys.argv[sys.argv.index("--out") + 1] if "--out" in sys.argv else None
    if sys.argv[1] == "file":
        I = [tuple(int(v) for v in line.split()) for line in open(sys.argv[2]) if line.strip() and not line.startswith("#")]
        eps = Fraction(sys.argv[3]); tag = sys.argv[2]
    else:
        p, q, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); eps = Fraction(sys.argv[4])
        I = [(a, a + l) for l in (p, q) for a in range(0, N - l + 1)]; tag = f"{{{p},{q}}} N={N}"
    lt = C.interval_poset(I)
    t0 = time.time()
    L, R, t = least_ratio(lt, float(eps))
    best = None
    for den in (10**6, 10**7, 10**8):
        r = exact_check(lt, L, R, den)
        if r is not None:
            best = r; break
    given = Fraction(max(b - a for a, b in I), min(b - a for a, b in I))
    print(f"{tag} n={len(I)} eps={eps}: LP ratio {t:.6f}; exact rational representation ratio "
          f"{(str(best) + ' = %.6f' % float(best)) if best is not None else 'not recovered'}; given ratio {given} ({time.time()-t0:.1f}s)")
    if best is not None and out:
        with open(out, "w") as f:
            f.write(f"# exact rational representation of the order of {tag}: interval -> (l, r); ratio {best}\n")
            for g, (l, r) in zip(I, rounded(L, R, den)):
                f.write(f"{g} {l} {r}\n")
    sys.exit(0 if best is not None else 1)
