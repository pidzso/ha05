"""positions_cpsat.py: third encoding of dim <= 3 (CP-SAT, integer positions per extension, all positions distinct
in each of the three orders, every incomparable pair in both orders among them), for an interval order read from a file.
Intervals closed, x<y iff r_x < l_y. Usage: python positions_cpsat.py <file with one interval "l r" per line>"""
import sys
import time
from fractions import Fraction
from ortools.sat.python import cp_model

R = [tuple(int(v) for v in line.split()) for line in open(sys.argv[1]) if line.strip() and not line.startswith("#")]
I = [(Fraction(a), Fraction(b)) for a, b in R]
n = len(I)
print("n =", n, "distinct:", len(set(I)) == n, "min len", min(b - a for a, b in I), "max len", max(b - a for a, b in I))
lt = [[I[x][1] < I[y][0] for y in range(n)] for x in range(n)]
# Fishburn check, direct: largest m with an induced m+1
m = 0
for y in range(n):
    inc = sorted([x for x in range(n) if x != y and not lt[x][y] and not lt[y][x]], key=lambda x: I[x])
    best = {}
    for x in inc:
        best[x] = 1 + max([best[z] for z in best if lt[z][x]] or [0])
    m = max(m, max(best.values()) if best else 0)
print("largest induced m+1: m =", m)

k = 3
md = cp_model.CpModel()
pos = [[md.NewIntVar(0, n - 1, "p%d_%d" % (i, x)) for x in range(n)] for i in range(k)]
for i in range(k):
    md.AddAllDifferent(pos[i])
inc = []
for x in range(n):
    for y in range(n):
        if lt[x][y]:
            for i in range(k):
                md.Add(pos[i][x] < pos[i][y])
        elif x < y and not lt[y][x]:
            inc.append((x, y))
for x, y in inc:
    b = [md.NewBoolVar("") for i in range(k)]
    c = [md.NewBoolVar("") for i in range(k)]
    for i in range(k):
        md.Add(pos[i][x] < pos[i][y]).OnlyEnforceIf(b[i])
        md.Add(pos[i][y] < pos[i][x]).OnlyEnforceIf(c[i])
    md.AddBoolOr(b)
    md.AddBoolOr(c)
s = cp_model.CpSolver()
s.parameters.num_workers = 2
s.parameters.max_time_in_seconds = 540
t = time.time()
st = s.Solve(md)
print("CP-SAT dim<=3:", s.StatusName(st), "%.1fs" % (time.time() - t))
