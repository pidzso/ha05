# check_p37.py: controls, the 40-element order of Remark 3.1, and P37 (Theorem A) with all 37 one-point
# deletions, by the colouring test of dimension_sat.py. Usage: python check_p37.py (from the package folder)
import sys, time, random
import dimension_sat as D


def dimtrace(P, name, maxd=5):
    t = time.time()
    res = []
    for d in range(1, maxd + 1):
        ok, info = D.dim_at_most(P, d)
        res.append((d, ok))
        if ok:
            print(f"{name}: n={P.n} dim={d} (<= {d-1} UNSAT, <= {d} SAT realizer verified) {time.time()-t:.1f}s", flush=True)
            return d
    print(name, "dim >", maxd)


t0 = time.time()
# controls
for k in (3, 4, 5):
    dimtrace(D.standard_example(k), f"S_{k}")
unit = [(a, a + 4) for a in range(0, 40)]  # unit interval order (length 4, integer starts)
dimtrace(D.interval_poset(unit), "unit-grid len4 a<40")
random.seed(1)
semi = [(x, x + 1.0) for x in [random.uniform(0, 12) for _ in range(40)]]
dimtrace(D.interval_poset(semi), "random semiorder 40")
kez = [(a, b) for a in range(1, 31) for b in range(1, 31) if b - a in (1, 8)]
dimtrace(D.interval_poset(kez), "Kezdy {1,8} on 1..30")
g15 = [(a, b) for a in range(1, 37) for b in range(1, 37) if b - a in (1, 5)]
dimtrace(D.interval_poset(g15), "grid {1,5} on 1..36")
T40 = D.read_intervals("orders/t40.txt")
PT = D.interval_poset(T40)
dimtrace(PT, "T40")
print("T40 4+1:", D.has_4plus1(PT))

# Theorem A
S = D.read_intervals("orders/p37.txt")
print("S37 size", len(S), "distinct", len(set(S)), "lengths", sorted(set(b - a for a, b in S)),
      "range", min(a for a, b in S), max(b for a, b in S))
P = D.interval_poset(S)
dimtrace(P, "S37")
print("S37 has 4+1:", D.has_4plus1(P))
# scaled by 1/3 lengths 1 and 2 -> C(2): relation invariant under positive scaling (trivial)
allok = True
for v in range(len(S)):
    S2 = S[:v] + S[v + 1:]
    Q = D.interval_poset(S2)
    ok, Ls = D.dim_at_most(Q, 3)
    ok2, _ = D.dim_at_most(Q, 2)
    print(f"delete {v} {S[v]}: dim<=3 {ok} (realizer verified), dim<=2 {ok2}", flush=True)
    allok &= ok
print("all deletions <= 3:", allok)
# twins in S37?
n = P.n
tw = [(x, y) for x in range(n) for y in range(x + 1, n)
      if all(P.lt[z][x] == P.lt[z][y] and P.lt[x][z] == P.lt[y][z] for z in range(n))]
print("twin pairs in S37:", tw)
print("total", round(time.time() - t0, 1), "s")
