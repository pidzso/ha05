# reference_check.py: checks of ha05.tex against its own data (tables, figures, sequences) and against the files in
# orders/, with the separately written dimension test of reference_dim.py.
# Usage: python reference_check.py basic | windows | seq | census <n>
import re, sys, time, itertools
from fractions import Fraction
import numpy as np
import reference_dim as D

def read_rows(path):
    return [[int(v) for v in line.split()] for line in open(path) if line.strip() and not line.startswith("#")]

tex = open("ha05.tex", encoding="utf-8").read()
what = sys.argv[1] if len(sys.argv) > 1 else "basic"
T0 = time.time()
def say(*a):
    print("[%6.1fs]" % (time.time() - T0), *a, flush=True)

# ---------- parse the paper ----------
tab = tex[tex.index(r"\begin{tabular}{rc@{\qquad}"):tex.index(r"\caption{The intervals of $P_{37}$")]
S37 = {}
for i, a, b in re.findall(r"(\d+) & \$\[(\d+),(\d+)\]\$", tab):
    S37[int(i)] = (int(a), int(b))
assert sorted(S37) == list(range(1, 38)), sorted(S37)
iv37 = [S37[i] for i in range(1, 38)]
rl = re.findall(r"\$L_(\d)\$: & ([\d ]+)\\\\", tex)
Lp = [[int(x) - 1 for x in r[1].split()] for r in rl]
rem = tex[tex.index(r"\begin{remark}\label{rem:T40}"):tex.index(r"For this order too")]
T40p = [(int(a), int(b)) for a, b in re.findall(r"\$\[(\d+),(\d+)\]\$", rem)]

if what == "basic":
    f37 = [tuple(r) for r in read_rows("orders/p37.txt")]
    say("S37 table == orders/p37.txt (same order):", iv37 == f37, "; table sorted by (a,b):", iv37 == sorted(iv37), len(iv37))
    f40 = [tuple(r) for r in read_rows("orders/t40.txt")]
    say("T40 remark == orders/t40.txt:", T40p == f40, len(T40p), len(set(T40p)))
    say("Table 2 realizer == orders/p37-realizer.txt:", [[x + 1 for x in L] for L in Lp] == read_rows("orders/p37-realizer.txt"))
    lens = [b - a for a, b in iv37]
    say("S37 lengths: len3", lens.count(3), "len6", lens.count(6), "min a", min(a for a, b in iv37), "max b", max(b for a, b in iv37))
    say("S37 subset of G(30,{3,6}):", set(iv37) <= set(D.grid(30, [3, 6])), "|G(30,{3,6})| =", len(D.grid(30, [3, 6])))
    say("T40 subset of G(30,{3,6}):", set(T40p) <= set(D.grid(30, [3, 6])))
    # figure fig:S37 coordinates: x = a/3*1.3
    fig = tex[tex.index(r"\begin{figure}[ht]"):tex.index(r"\label{fig:S37}")]
    segs = re.findall(r"\\draw\[thick\] \(([\d.]+),([\d.]+)\) -- \(([\d.]+),([\d.]+)\); \\node\[font=\\tiny,above\] at \(([\d.]+),[\d.]+\) \{(\d+)\}", fig)
    bad = 0; rows = {}
    for x1, y1, x2, y2, xm, lab in segs:
        a, b = S37[int(lab)]
        if abs(float(x1) - a / 3 * 1.3) > 1e-3 or abs(float(x2) - b / 3 * 1.3) > 1e-3 or y1 != y2:
            bad += 1
        rows.setdefault(y1, []).append((a, b))
    overl = 0
    for y, L in rows.items():
        L.sort()
        for (a, b), (c, d) in zip(L, L[1:]):
            if not b < c:
                overl += 1
    say("fig:S37 segments", len(segs), "coordinate mismatches", bad, "rows", len(rows), "touching/overlapping neighbours in a row", overl)

    P = D.from_intervals(iv37)
    say("P37 critical pairs", len(P.critical_pairs()))
    # height
    h = [1] * 37
    order = sorted(range(37), key=lambda i: iv37[i])
    for j in order:
        for i in range(37):
            if P.lt[i, j]:
                h[j] = max(h[j], h[i] + 1)
    say("P37 height", max(h))
    # no induced 4+1
    def maxk(P, iv):
        best = 0
        for z in range(P.n):
            S = [x for x in range(P.n) if P.inc(x, z)]
            S.sort(key=lambda x: iv[x])
            L = {}
            for x in S:
                L[x] = 1 + max([L[y] for y in S if P.lt[y, x] and y in L] or [0])
            best = max(best, max(L.values()) if L else 0)
        return best
    say("P37 largest k with induced k+1:", maxk(P, iv37))
    # printed realizer
    ok, msg = D.check_realizer(P, Lp)
    say("printed L1..L4 realizer of P37:", ok, msg, [len(L) for L in Lp])
    for idx, L in enumerate(Lp):
        ok1, msg1 = D.check_realizer(P, [L]) if False else (None, None)
    # each L_j a linear extension individually
    for idx, L in enumerate(Lp):
        p = {x: i for i, x in enumerate(L)}
        viol = [(x + 1, y + 1) for x in range(37) for y in range(37) if P.lt[x, y] and p[x] > p[y]]
        say(" L%d permutation %s, violations %d" % (idx + 1, sorted(L) == list(range(37)), len(viol)))
    # controls
    for k in (3, 4):
        Sk = D.standard_example(k)
        say("control S_%d dimension" % k, D.dimension(Sk)[0])
    # dimension of P37, two solvers
    for sv in ("cadical153", "glucose4"):
        ok3, _ = D.dim_at_most(P, 3, solver=sv)
        say("P37 dim<=3 (%s):" % sv, ok3)
    ok4, L4 = D.dim_at_most(P, 4)
    say("P37 dim<=4:", ok4)
    ok3b, _ = D.dim_at_most(P, 3, init2=False)
    say("P37 dim<=3 without the initial 2-cycles:", ok3b)
    # deletions
    allok = True
    for x in range(37):
        iv = [iv37[i] for i in range(37) if i != x]
        Q = D.from_intervals(iv)
        a, _ = D.dim_at_most(Q, 3)
        b, _ = D.dim_at_most(Q, 2)
        if not (a and not b):
            allok = False; say("deletion", x + 1, a, b)
    say("all 37 deletions have dim exactly 3:", allok)
    # 2-cycle graph colourability (3 colours) for P37 and T40
    from pysat.solvers import Solver
    def two_cycle_3col(Q):
        pairs = Q.critical_pairs(); m = len(pairs)
        a = np.array([q[0] for q in pairs]); b = np.array([q[1] for q in pairs])
        A = Q.le[np.ix_(a, b)]; M = np.triu(A & A.T, 1)
        s = Solver(name="cadical153")
        for p in range(m): s.add_clause([3 * p + c + 1 for c in range(3)])
        E = [(int(p), int(q)) for p, q in zip(*np.nonzero(M))]
        for p, q in E:
            for c in range(3): s.add_clause([-(3 * p + c + 1), -(3 * q + c + 1)])
        r = s.solve(); s.delete(); return m, len(E), r
    say("P37 2-cycle graph (pairs, edges, 3-colourable):", two_cycle_3col(P))
    Q40 = D.from_intervals(T40p)
    say("T40 2-cycle graph (pairs, edges, 3-colourable):", two_cycle_3col(Q40))
    say("T40 dim<=3:", D.dim_at_most(Q40, 3)[0], "dim<=4:", D.dim_at_most(Q40, 4)[0], "maxk", maxk(Q40, T40p))
    # I(0,10), I(0,11)
    for n in (10, 11):
        I = sorted((a, b) for a in range(n + 1) for b in range(a, n + 1))
        Q = D.from_intervals(I)
        say("I(0,%d): %d elements, dim<=2 %s, dim<=3 %s, dim<=4 %s" % (n, len(I), D.dim_at_most(Q, 2)[0], D.dim_at_most(Q, 3)[0], D.dim_at_most(Q, 4)[0]))
        say("  I(0,%d) == G(%d,{0..%d}):" % (n, n, n), I == D.grid(n, range(n + 1)))
    # grid sizes
    for p, N in ((8, 91), (10, 120), (12, 144), (14, 168)):
        say("|G(%d,{%d,%d})| = %d" % (N, p, p + 2, len(D.grid(N, [p, p + 2]))))
    say("Kezdy 51:", len([(a, a + l) for l in (1, 8) for a in range(1, 31 - l)]))

if what == "windows":
    for lams, N in (([4, 6], 48), ([4, 6], 49), ([6, 8], 68), ([6, 8], 69), ([8, 10], 91)):
        Q = D.from_intervals(D.grid(N, lams))
        t = time.time(); r = D.dim_at_most(Q, 3)[0]
        say("G(%d,%s) n=%d dim<=3: %s (%.1fs)" % (N, lams, Q.n, r, time.time() - t))

if what == "seq":
    def is_seq(S, s, periodic):
        n = len(S)
        rng = range(n)
        for i in rng:
            for d in range(1, s + 1):
                j = i + d
                if periodic: j %= n
                elif j >= n: continue
                if S[i] <= S[j]:
                    return False
        return True
    m = re.search(r"For \$m=5\$ the sequence of period \$12\$\s*\\\[(.*?)\\dots", tex, re.S).group(1)
    seq5 = [frozenset(int(x) for x in g.split(",")) for g in re.findall(r"\\\{([\d,]+)\\\}", m)]
    say("g(5) sequence:", len(seq5), [sorted(x) for x in seq5])
    say(" periodic (5,10)-sequence:", is_seq(seq5, 10, True), " (5,11):", is_seq(seq5, 11, True))
    m4 = re.search(r"the sequence of period \$6\$\s*\\\[(.*?)\\dots", tex, re.S).group(1)
    seq4 = [frozenset(int(x) for x in g.split(",")) for g in re.findall(r"\\\{([\d,]+)\\\}", m4)]
    say("(4,5) sequence:", [sorted(x) for x in seq4], "periodic (4,5):", is_seq(seq4, 5, True))
    # figure fig:seq
    fig = tex[tex.index(r"\begin{figure}[ht]", tex.index("Part (b) is computed")):tex.index(r"\label{fig:seq}")]
    filled = re.findall(r"\\fill \(([\d.]+),([\d.]+)\) circle", fig)
    yrow = {"1.35": 1, "0.90": 2, "0.45": 3, "0.00": 4}
    cols = {}
    for x, y in filled:
        cols.setdefault(round(float(x) / 0.55) + 1, set()).add(yrow[y])
    figseq = [frozenset(cols.get(c, set())) for c in range(1, 13)]
    say("fig:seq columns:", [sorted(x) for x in figseq], " == two periods of text sequence:", figseq == seq4 + seq4)
    # H(m,s) by SAT
    from pysat.solvers import Solver
    def exists(mm, s, L):
        v = lambda i, k: i * mm + k + 1
        nxt = [L * mm + 1]
        def new():
            nxt[0] += 1; return nxt[0] - 1
        cl = []
        for i in range(L):
            for j in range(i + 1, min(L, i + s + 1)):
                ys = []
                for k in range(mm):
                    y = new(); ys.append(y)
                    cl += [[-y, v(i, k)], [-y, -v(j, k)]]
                cl.append(ys)
        sv = Solver(name="cadical153", bootstrap_with=cl)
        r = sv.solve(); sv.delete(); return r
    for mm, s, H in ((2, 2, 4), (2, 3, 4), (2, 4, 4), (3, 3, 10), (3, 4, 8), (3, 5, 8), (4, 6, 24)):
        say("H(%d,%d)=%d: length H exists %s, length H+1 exists %s" % (mm, s, H, exists(mm, s, H), exists(mm, s, H + 1)))
    # antichain sequence for m=6 is a (6,19) sequence
    A6 = [frozenset(c) for c in itertools.combinations(range(1, 7), 3)]
    say("m=6 antichain cycling periodic (6,19):", is_seq(A6, 19, True))
    # abstract word count
    ab = tex[tex.index(r"\begin{abstract}") + 16:tex.index(r"\end{abstract}")]
    say("abstract words (whitespace tokens):", len(ab.split()))

if what == "census":
    # twin-free interval orders = binary upper triangular matrices, n ones, no zero row/col; dims for n<=N
    N = int(sys.argv[2])
    for n in range(1, N + 1):
        counts = {}
        tot = 0
        for k in range(1, n + 1):
            cells = [(i, j) for i in range(k) for j in range(i, k)]
            for ch in itertools.combinations(cells, n):
                rows = {i for i, j in ch}; colsj = {j for i, j in ch}
                if len(rows) < k or len(colsj) < k:
                    continue
                tot += 1
                Q = D.from_intervals(list(ch))
                d, Ls = D.dimension(Q, start=1)
                counts[d] = counts.get(d, 0) + 1
        say("n=%d twin-free=%d dims=%s" % (n, tot, dict(sorted(counts.items()))))
