"""least_windows.py: exact least window N(p,q) such that the grid G(N,{p,q}) = {[a,a+l]: l in {p,q},
0<=a, a+l<=N} has dimension 4. Dimension does not decrease with N (each grid is an induced subposet
of the next), so binary search is valid. 'dim >= 4' is certified by non-3-colourability of the graph
of alternating 2-cycles (two_cycle_graph.colourable, CaDiCaL 1.9.5) or else by test A of
dimension_ab.py; 'dim <= 3' by a realizer from test A, checked. Search range (lo, hi] with default
lo = 2q and hi = 13p; the program asserts that lo is 3-dimensional (exit code 1 otherwise).
Usage: python least_windows.py "p,q;p,q" [Nlo Nhi]"""
import sys, time
import dimension_ab as C
import two_cycle_graph as G


def grid(p, q, N):
    return [(a, a + l) for l in (p, q) for a in range(0, N - l + 1)]


def is4(p, q, N):
    I = grid(p, q, N)
    lt = C.interval_poset(I)
    cp = C.critical_pairs(lt)
    E2, _ = G.hyperedges(lt, cp, False)
    if not G.colourable(len(cp), E2):
        return True, "G2"
    ok, orders = C.dim_le_cegar(lt, 3)
    if ok:
        assert C.check_realizer(lt, orders)
        return False, "realizer"
    return True, "testA"


for s in sys.argv[1].split(";"):
    p, q = (int(v) for v in s.split(","))
    lo = int(sys.argv[2]) if len(sys.argv) > 3 else 2 * q
    hi = int(sys.argv[3]) if len(sys.argv) > 3 else 13 * p
    t = time.time()
    r, how = is4(p, q, hi)
    if not r:
        print(f"{{{p},{q}}}: N={hi} still 3-dimensional ({time.time()-t:.0f}s)", flush=True); continue
    hiw = how
    # invariant: is4(hi) true, is4(lo) false (lo assumed small enough; checked)
    r, how = is4(p, q, lo)
    assert not r, "lower end already 4-dimensional"
    low = how
    while hi - lo > 1:
        mid = (lo + hi) // 2
        r, how = is4(p, q, mid)
        if r:
            hi, hiw = mid, how
        else:
            lo, low = mid, how
    n = len(grid(p, q, hi))
    print(f"{{{p},{q}}} ratio {q/p:.4f}: least N = {hi} (n={n}, certified by {hiw}); N={lo} 3-dimensional ({low}) ({time.time()-t:.0f}s)", flush=True)
