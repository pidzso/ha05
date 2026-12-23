"""two_cycle_graph.py: is the 'short alternating cycle' hypergraph on the critical pairs 3-colourable?
Vertices: critical pairs (a,b) (b must go below a in some extension). Hyperedges: alternating
cycles of length 2 (always) and of length 3 (if --three). Colourability decided by CaDiCaL 1.9.5.
Non-3-colourability proves dim >= 4 (Corollary 2.4). Used as a module by least_windows.py and
two_scale_grids.py.
Usage: python two_cycle_graph.py p q N [--three]   (grid {[a,a+l]: l in {p,q}, 0<=a, a+l<=N})"""
import sys, time
from pysat.solvers import Solver
import dimension_ab as C


def le(lt, x, y):
    return x == y or lt[x][y]


def hyperedges(lt, cp, three):
    m = len(cp)
    E2 = [(i, j) for i in range(m) for j in range(i + 1, m)
          if le(lt, cp[i][0], cp[j][1]) and le(lt, cp[j][0], cp[i][1])]
    E3 = []
    if three:
        succ = [set(j for j in range(m) if le(lt, cp[i][0], cp[j][1])) for i in range(m)]
        for i in range(m):
            for j in succ[i]:
                if j <= i:
                    continue
                for k in succ[j]:
                    if k <= i or k == j:
                        continue
                    if i in succ[k]:
                        E3.append((i, j, k))
                # other orientation i -> k -> j -> i handled when j,k swapped
    return E2, E3


def colourable(m, edges, k=3):
    var = lambda i, c: i * k + c + 1
    with Solver(name="cadical195") as s:
        for i in range(m):
            s.add_clause([var(i, c) for c in range(k)])
        for e in edges:
            for c in range(k):
                s.add_clause([-var(i, c) for i in e])
        return s.solve()


if __name__ == "__main__":
    p, q, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    three = "--three" in sys.argv
    I = [(a, a + l) for l in (p, q) for a in range(0, N - l + 1)]
    lt = C.interval_poset(I)
    cp = C.critical_pairs(lt)
    t = time.time()
    E2, E3 = hyperedges(lt, cp, three)
    r2 = colourable(len(cp), E2)
    msg = f"{{{p},{q}}} N={N} n={len(I)} cp={len(cp)} E2={len(E2)} 3-colourable(E2): {r2}"
    if three:
        msg += f" E3={len(E3)} 3-colourable(E2+E3): {colourable(len(cp), E2 + E3)}"
    print(msg, f"({time.time()-t:.1f}s)")
