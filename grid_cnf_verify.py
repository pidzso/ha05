"""grid_cnf_verify.py: checks that a CNF written by grid_certificate.py encodes '3-colouring of a graph of
alternating 2-cycles' of the grid G(N,{p,p+2}), using only the definitions:
 - each vertex line (a pair of intervals) consists of two grid intervals (integer endpoints,
   length p or p+2, inside [0,N]) that are incomparable (they meet: r_a >= l_b and r_b >= l_a);
 - the CNF has exactly one clause [3i+1,3i+2,3i+3] per vertex i, and every other clause has the
   form [-(3i+c+1), -(3j+c+1)] with i != j, and for every such pair (i,j) the pairs
   (a,b) = vertex i, (c,d) = vertex j satisfy a <= d and c <= b (x <= y: x = y or r_x < l_y).
Then an unsatisfiability proof of the CNF (checked by a DRUP checker) shows that the incomparable
pairs cannot be 3-coloured without a monochromatic alternating 2-cycle, so dim >= 4 (Corollary 2.4).
Exit code 1 (an assertion error) if any check fails.
Usage: python grid_cnf_verify.py p N pairs.txt file.cnf [--sub]"""
import sys
p, N = int(sys.argv[1]), int(sys.argv[2])
V = []
for line in open(sys.argv[3]):
    if line.startswith("#"):
        continue
    a0, a1, b0, b1 = (int(v) for v in line.split())
    V.append(((a0, a1), (b0, b1)))
ok_iv = lambda x: x[1] - x[0] in (p, p + 2) and 0 <= x[0] and x[1] <= N
le = lambda x, y: x == y or x[1] < y[0]
for a, b in V:
    assert ok_iv(a) and ok_iv(b) and a != b, (a, b)
    assert a[1] >= b[0] and b[1] >= a[0], ("comparable", a, b)
m = len(V)
seen_vertex = [False] * m
edges = set()
nclauses = 0
for line in open(sys.argv[4]):
    if line.startswith("p") or line.startswith("c") or not line.strip():
        continue
    lits = [int(v) for v in line.split()]
    assert lits[-1] == 0; lits = lits[:-1]; nclauses += 1
    if all(l > 0 for l in lits):
        i = (lits[0] - 1) // 3
        assert sorted(lits) == [3 * i + 1, 3 * i + 2, 3 * i + 3], lits
        seen_vertex[i] = True
    else:
        assert len(lits) == 2 and lits[0] < 0 and lits[1] < 0, lits
        u, v = -lits[0] - 1, -lits[1] - 1
        i, ci, j, cj = u // 3, u % 3, v // 3, v % 3
        assert ci == cj and i != j and i < m and j < m
        (a, b), (c, d) = V[i], V[j]
        assert le(a, d) and le(c, b), ("not an alternating 2-cycle", V[i], V[j])
        edges.add((min(i, j), max(i, j)))
if "--sub" not in sys.argv:  # a sub-CNF (core) may omit vertex clauses: fewer clauses, still sound
    assert all(seen_vertex)
print(f"CNF OK ({sum(seen_vertex)} vertex clauses): {m} vertices (incomparable pairs of G({N},{{{p},{p+2}}})), {len(edges)} edges, each an alternating 2-cycle; {nclauses} clauses")
