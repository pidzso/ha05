"""two_scale_grids.py: the orders Q(W,M,J) of Proposition 4.6, as the intervals [K s + a, K(s+M) + b],
0 <= s < W, 0 <= a,b <= J, K = J+1. For K > J the order does not depend on K: x < y iff s_y - s_x > M,
or s_y - s_x = M and a_y > b_x. Twins are removed (one element per pair of down-set and up-set), then
the program decides whether the graph of alternating 2-cycles on the critical pairs is 3-colourable
(two_cycle_graph.colourable, CaDiCaL 1.9.5) and, if it is, runs test A of dimension_ab.py for
dim <= 3, whose realizer is checked against the order.
Usage: python two_scale_grids.py W M J [--ab] (--ab: only a <= b)"""
import sys, time
import dimension_ab as C
import two_cycle_graph as G


def Q(W, M, J, ab=False, K=None):
    K = K or J + 1
    return [(K * s + a, K * (s + M) + b) for s in range(W) for a in range(J + 1) for b in range(J + 1)
            if not ab or a <= b]


def dedupe(I):
    lt = C.interval_poset(I)
    n = len(I)
    key = {}
    keep = []
    for x in range(n):
        k = (tuple(lt[z][x] for z in range(n)), tuple(lt[x][z] for z in range(n)))
        if k not in key:
            key[k] = x; keep.append(x)
    return [I[x] for x in keep]


if __name__ == "__main__":
    W, M, J = (int(v) for v in sys.argv[1:4]); ab = "--ab" in sys.argv
    t = time.time()
    I = dedupe(Q(W, M, J, ab))
    lt = C.interval_poset(I)
    cp = C.critical_pairs(lt)
    E2, _ = G.hyperedges(lt, cp, False)
    g2 = G.colourable(len(cp), E2)
    ok3 = C.dim_le_cegar(lt, 3)[0] if g2 else False
    print(f"Q(W={W},M={M},J={J}{',a<=b' if ab else ''}) twin-free n={len(I)} cp={len(cp)} G2 3-col: {g2} dim<=3: {ok3} ({time.time()-t:.1f}s)", flush=True)
