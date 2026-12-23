"""ratio_grids.py: test the small-ratio grids G(N,{p,p+2}) with test A of dimension_ab.py (cycles
asserted to be genuine alternating cycles) and, where cheap, test B.
Usage: python ratio_grids.py [p N ...]  (default: the five cases below)"""
import time, sys
import dimension_ab as C
cases = ((8, 92, True), (8, 91, False), (10, 120, False), (12, 144, False), (14, 168, False))
if len(sys.argv) > 2:
    a = [int(v) for v in sys.argv[1:]]
    cases = [(a[i], a[i + 1], False) for i in range(0, len(a), 2)]
for p, N, doB in cases:
    I = [(a, a + l) for l in (p, p + 2) for a in range(0, N - l + 1)]
    lt = C.interval_poset(I)
    t = time.time(); A = C.dim_le_cegar(lt, 3)[0]; msg = f"{{{p},{p+2}}} N={N} n={len(I)} m+1={C.max_m_plus_1(lt)} A dim<=3: {A} ({time.time()-t:.1f}s)"
    if doB:
        t = time.time(); B = C.dim_le_order(lt, 3)[0]; msg += f" B dim<=3: {B} ({time.time()-t:.1f}s)"
    t = time.time(); A4 = C.dim_le_cegar(lt, 4)[0]; msg += f" dim<=4 realizer checked: {A4} ({time.time()-t:.1f}s)"
    print(msg, flush=True)
