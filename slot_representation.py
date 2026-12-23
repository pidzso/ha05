"""slot_representation.py: exact test of the map of Lemma 4.4 for the grid G(N,{p,q}), 0 < p < q.
Integer value v gets the slot [v(w+g), v(w+g)+w]. Short interval [a,a+p] -> [a(w+g), (a+p)(w+g)+w]
(left at slot start, right at slot end); long interval [a,a+q] -> [a(w+g)+w/2, (a+q)(w+g)+w/2]
(both at slot middle). Lemma 4.4 (w = 1): this represents the same order for every g > 0; lengths
p(w+g)+w and q(w+g), ratio q(w+g)/(p(w+g)+w) -> q/(p+1) as g -> 0.
This program recomputes both orders with Fractions on all ordered pairs, compares them, and prints
the ratio. Exit code 1 if the orders differ.
Usage: python slot_representation.py p q N g_num/g_den [w]"""
import sys
from fractions import Fraction as F
p, q, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); g = F(sys.argv[4]); w = F(sys.argv[5]) if len(sys.argv) > 5 else F(1)
I = [(a, a + l) for l in (p, q) for a in range(0, N - l + 1)]
J = []
for a, b in I:
    if b - a == p:
        J.append((a * (w + g), b * (w + g) + w))
    else:
        J.append((a * (w + g) + w / 2, b * (w + g) + w / 2))
n = len(I)
same = all((I[x][1] < I[y][0]) == (J[x][1] < J[y][0]) for x in range(n) for y in range(n))
lens = [r - l for l, r in J]
ratio = max(lens) / min(lens)
print(f"G({N},{{{p},{q}}}) n={n} g={g} w={w}: same order {same}; lengths {min(lens)}..{max(lens)}; ratio {ratio} = {float(ratio):.7f}; q/(p+1) = {q/(p+1):.7f}")
sys.exit(0 if same else 1)
