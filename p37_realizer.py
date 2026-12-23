# p37_realizer.py: the realizer of size 4 of P37 printed in Table 2, computed by the colouring test of
# dimension_sat.py and checked again from the intervals alone. Usage: python p37_realizer.py
import sys
import dimension_sat as D

S = D.read_intervals("orders/p37.txt")
S = sorted(S)  # label 1..37 by (left, right)
P = D.interval_poset(S)
ok3, _ = D.dim_at_most(P, 3)
ok4, Ls = D.dim_at_most(P, 4)
print("dim<=3:", ok3, " dim<=4:", ok4)

# independent check of the realizer, from the intervals only
n = len(S)
lt = lambda x, y: S[x][1] < S[y][0]
for L in Ls:
    assert sorted(L) == list(range(n))
    pos = {x: i for i, x in enumerate(L)}
    for x in range(n):
        for y in range(n):
            if lt(x, y):
                assert pos[x] < pos[y]
for x in range(n):
    for y in range(n):
        if x != y and not lt(x, y) and not lt(y, x):
            assert any(L.index(y) < L.index(x) for L in Ls)
print("realizer verified independently")
for i, (a, b) in enumerate(S):
    print(i + 1, a, b, b - a)
for L in Ls:
    print(" ".join(str(x + 1) for x in L))
# height and number of critical pairs (descriptive only)
cps = P.critical_pairs()
print("critical pairs", len(cps))
