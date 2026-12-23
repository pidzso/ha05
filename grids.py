# grids.py: dimension of the grids G(N,{p,q}) by the colouring test of dimension_sat.py.
# Usage: python grids.py k3 p,N ...      (dim <= 3 and dim <= 4 of G(N,{p,p+2}))
#        python grids.py k4 p,q,N ...    (dim <= 3 of G(N,{p,q}))
#        python grids.py minN p q lo hi  (binary search for the least N in (lo,hi] with dim > 3; exit code 1 if there is none)
import sys, time
import dimension_sat as D


def grid(p, q, N):
    return [(a, a + l) for l in (p, q) for a in range(0, N - l + 1)]


def run(p, q, N, ds=(3, 4)):
    iv = grid(p, q, N)
    P = D.interval_poset(iv)
    out = []
    for d in ds:
        t = time.time()
        ok, info = D.dim_at_most(P, d)
        out.append(f"dim<={d}:{'SAT(realizer verified)' if ok else 'UNSAT'}")
        print(f"  {{{p},{q}}} N={N} n={P.n} dim<={d}: {ok} {time.time()-t:.1f}s", flush=True)
    return out


mode = sys.argv[1]
if mode == "k3":
    for (p, N) in [(int(a), int(b)) for a, b in (x.split(",") for x in sys.argv[2:])]:
        print(f"K3 case p={p} N={N}", flush=True)
        run(p, p + 2, N)
elif mode == "k4":
    for (p, q, N) in [tuple(int(v) for v in x.split(",")) for x in sys.argv[2:]]:
        print(f"K4 case {{{p},{q}}} N={N}", flush=True)
        run(p, q, N, ds=(3,))
elif mode == "minN":
    p, q, lo, hi = map(int, sys.argv[2:6])
    # monotone in N (grid at N is an induced subposet of grid at N+1); binary search least N with dim>3
    while lo < hi:
        mid = (lo + hi) // 2
        P = D.interval_poset(grid(p, q, mid))
        t = time.time()
        ok, _ = D.dim_at_most(P, 3)
        print(f"  {{{p},{q}}} N={mid} n={P.n} dim<=3 {ok} {time.time()-t:.1f}s", flush=True)
        if ok:
            lo = mid + 1
        else:
            hi = mid
    P = D.interval_poset(grid(p, q, lo))
    t = time.time()
    ok, _ = D.dim_at_most(P, 3)
    print(f"  {{{p},{q}}} N={lo} n={P.n} dim<=3 {ok} {time.time()-t:.1f}s (final check)", flush=True)
    if ok:
        print(f"no N with dim>3 for {{{p},{q}}} in the searched range")
        sys.exit(1)
    print(f"least N with dim>3 for {{{p},{q}}} in searched range: {lo}")
