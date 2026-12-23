"""representation_check.py: reads a representation file written by grid_certificate.py or least_ratio_lp.py
(lines 'interval l r', the interval as '(a, b)' with integers, l and r exact rationals) and checks with
Fractions that the rational intervals give the same order as the integer intervals (x < y iff r_x < l_y,
closed intervals, on all ordered pairs), that l <= r, and prints the exact ratio max length / min length.
With a second argument, a file of the folder orders/ (one interval 'left right' per line), it also checks
that the integer intervals of the representation file are exactly the intervals of that file, in the same
order, so that the representation is one of that order.
Exit code 1 if the orders differ or a check fails.
Usage: python representation_check.py file [orders-file]"""
import sys, ast
from fractions import Fraction as F
G = []; Q = []
for line in open(sys.argv[1]):
    if line.startswith("#"):
        continue
    k = line.index(")")
    G.append(ast.literal_eval(line[:k + 1])); l, r = line[k + 1:].split(); Q.append((F(l), F(r)))
n = len(G)
assert len(set(G)) == n and all(l <= r for l, r in Q)
same = all((G[x][1] < G[y][0]) == (Q[x][1] < Q[y][0]) for x in range(n) for y in range(n))
lens = [r - l for l, r in Q]
print(f"{sys.argv[1]}: n={n} same order {same}; min length {min(lens)}, max length {max(lens)}, ratio {max(lens)/min(lens)} = {float(max(lens)/min(lens)):.7f}")
keys = True
if len(sys.argv) > 2:
    O = [tuple(int(v) for v in line.split()) for line in open(sys.argv[2]) if line.strip() and not line.startswith("#")]
    keys = (O == [tuple(g) for g in G])
    print(f"intervals equal to {sys.argv[2]} (same order of lines): {keys} ({len(O)} intervals)")
sys.exit(0 if same and keys else 1)
