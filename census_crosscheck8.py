# census_crosscheck8.py: recomputes, with the SAT colouring test of dimension_sat.py, the dimension of every
# twin-free interval order on 8 elements listed with its dimension by census_enum (file census/twinfree-8.txt,
# one order per line: canonical key in hex, one byte 16*l+r per element, then the dimension found by census_enum).
# Usage: python census_crosscheck8.py
import sys, time, collections
import dimension_sat as D
t=time.time(); bad=0; hist=collections.Counter()
for line in open("census/twinfree-8.txt"):
    k, d = line.split(); d=int(d); b=bytes.fromhex(k); n=len(b)
    lt=[[ (b[x]&15) < (b[y]>>4) for y in range(n)] for x in range(n)]
    P=D.Poset(n,lt)
    dd=1
    while not D.dim_at_most(P,dd)[0]: dd+=1
    hist[dd]+=1
    if dd!=d: bad+=1
print("python dims", dict(hist), "disagreements", bad, f"{time.time()-t:.1f}s")
