"""grid_windows_scan.py: grids with given integer lengths: least window N with dimension >= 4, testing every N
from 2*max(L) upwards with test A of dimension_ab.py; prints None if every window up to Nmax has dimension <= 3.
Usage: python grid_windows_scan.py "p,q;p,q;..." <Nmax> [Nstep] [Nmin]"""
import sys, time
import dimension_ab as C

Ls = [tuple(int(v) for v in s.split(",")) for s in sys.argv[1].split(";")]
Nmax = int(sys.argv[2]); step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
Nmin = int(sys.argv[4]) if len(sys.argv) > 4 else 0
for L in Ls:
    t = time.time(); found = None
    for N in range(max(Nmin, 2 * max(L)), Nmax + 1, step):
        I = [(a, a + l) for l in L for a in range(0, N - l + 1)]
        lt = C.interval_poset(I)
        if not C.dim_le_cegar(lt, 3)[0]:
            found = (N, len(I), C.max_m_plus_1(lt)); break
    print(f"L={L} ratio={max(L)/min(L):.3f}: first N with dim 4: {found} ({time.time()-t:.1f}s)", flush=True)
