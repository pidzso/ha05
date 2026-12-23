"""check_order_ab.py: verify a claimed 4-dimensional interval order given as closed intervals.
Usage: python check_order_ab.py <file with one interval "l r" per line, # for comments>
Prints n, the length set and ratio max/min (the order lies in C(ratio) by its own
representation), twin count, largest induced m+1, dim<=3 by tests A and B of dimension_ab.py,
dim<=4 with a checked realizer, and whether every one-point deletion has dim<=3 (irreducible)."""
import sys
from fractions import Fraction
import dimension_ab as C

I = [tuple(int(v) for v in line.split()) for line in open(sys.argv[1]) if line.strip() and not line.startswith("#")]
assert len(set(I)) == len(I) and all(isinstance(a, int) and isinstance(b, int) and a < b for a, b in I)
lens = sorted(set(b - a for a, b in I))
lt = C.interval_poset(I)
n = len(I)
print("n =", n, "lengths", lens, "ratio", Fraction(lens[-1], lens[0]))
print("twin-free size", len(C.remove_twins(lt)), "largest induced m+1:", C.max_m_plus_1(lt))
a3 = C.dim_le_cegar(lt, 3)[0]; b3 = C.dim_le_order(lt, 3)[0]
ok4, orders = C.dim_le_cegar(lt, 4)
print("dim<=3 test A:", a3, " test B:", b3, " dim<=4 (realizer checked):", ok4 and C.check_realizer(lt, orders))
red = [I[i] for i in range(n) if not C.dim_le_cegar(C.sub(lt, [j for j in range(n) if j != i]), 3)[0]]
print("points whose deletion keeps dim 4:", red, "-> irreducible" if not red else "")
