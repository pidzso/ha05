# solver_crosscheck.py: the colouring test of dimension_sat.py with Glucose 4 instead of CaDiCaL 1.5.3,
# on P37 and on G(91,{8,10}). Usage: python solver_crosscheck.py
import os, time
os.environ["DIM_SOLVER"] = "glucose4"
import dimension_sat as D
print("solver", D.SOLVER)
S = D.read_intervals("orders/p37.txt")
for name, iv in [("S37", S), ("{8,10} N=91", [(a, a + l) for l in (8, 10) for a in range(0, 91 - l + 1)])]:
    t = time.time()
    ok, _ = D.dim_at_most(D.interval_poset(iv), 3)
    print(name, "dim<=3", ok, f"{time.time()-t:.1f}s", flush=True)
