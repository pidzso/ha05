# figures.py: TikZ coordinates for Figures 1-3 of ha05.tex, computed from the data, written to figures/;
# sequence checks; and a check that every generated line occurs verbatim in ha05.tex. Usage: python figures.py
S = sorted(tuple(int(v) for v in line.split()) for line in open("orders/p37.txt") if line.strip() and not line.startswith("#"))
print("n", len(S), "len3", sum(b - a == 3 for a, b in S), "len6", sum(b - a == 6 for a, b in S),
      "min", min(a for a, b in S), "max", max(b for a, b in S))

def rows(ivs):
    # first fit; a row holds intervals separated by a positive gap
    ends, res = [], []
    for a, b in ivs:
        for r, e in enumerate(ends):
            if e < a:
                ends[r] = b; res.append(r); break
        else:
            ends.append(b); res.append(len(ends) - 1)
    return res

# Figure 1: S37, x = endpoint/3 (lengths 1 and 2), unit 1.3cm per length unit
R = rows(S)
nr = max(R) + 1
u = 1.3
lines = []
for i, ((a, b), r) in enumerate(zip(S, R)):
    y = 0.42 * (nr - 1 - r) + 0.5
    lines.append(r"\draw[thick] (%.4f,%.2f) -- (%.4f,%.2f); \node[font=\tiny,above] at (%.4f,%.2f) {%d};"
                 % (a / 3 * u, y, b / 3 * u, y, (a + b) / 6 * u, y - 0.08, i + 1))
    lines.append(r"\fill (%.4f,%.2f) circle (0.9pt); \fill (%.4f,%.2f) circle (0.9pt);" % (a / 3 * u, y, b / 3 * u, y))
lines.append(r"\draw[->] (0,0) -- (%.4f,0);" % (10 * u + 0.4))
for k in range(0, 11):
    lines.append(r"\draw (%.4f,0.06) -- (%.4f,-0.06) node[below,font=\scriptsize] {%d};" % (k * u, k * u, k))
open("figures/fig-s37.tex", "w").write("\n".join(lines) + "\n")
print("rows", nr)

# Figure 2: grid G(12,{4,6})
G = sorted([(a, a + l) for l in (4, 6) for a in range(0, 13) if a + l <= 12], key=lambda x: (x[1] - x[0], x[0]))
lines = []
u2 = 0.75
y = 0.4
for l in (4, 6):
    part = [x for x in G if x[1] - x[0] == l]
    R = rows(part)
    nr2 = max(R) + 1
    for (a, b), r in zip(part, R):
        yy = y + 0.3 * r
        lines.append(r"\draw[thick] (%.3f,%.2f) -- (%.3f,%.2f); \fill (%.3f,%.2f) circle (0.9pt); \fill (%.3f,%.2f) circle (0.9pt);"
                     % (a * u2, yy, b * u2, yy, a * u2, yy, b * u2, yy))
    lines.append(r"\node[font=\scriptsize,anchor=west] at (%.3f,%.2f) {length %d};" % (12 * u2 + 0.3, y + 0.3 * (nr2 - 1) / 2, l))
    y += 0.3 * nr2 + 0.35
lines.append(r"\draw[->] (0,0) -- (%.3f,0);" % (12 * u2 + 0.3))
for k in range(0, 13):
    lines.append(r"\draw (%.3f,0.06) -- (%.3f,-0.06) node[below,font=\scriptsize] {%d};" % (k * u2, k * u2, k))
open("figures/fig-grid.tex", "w").write("\n".join(lines) + "\n")
print("grid size", len(G))

# sequences
def check_periodic(seq, s, reps=6):
    long = seq * reps
    for i in range(len(long)):
        for j in range(i + 1, min(len(long), i + s + 1)):
            if long[i] <= long[j]:
                return False
    return True

P6 = [{2, 3}, {1, 3}, {1, 4}, {2, 4}, {1, 2}, {3, 4}]
P12 = [{4, 5}, {2, 3, 5}, {3, 5}, {1, 2, 5}, {1, 5}, {1, 2, 3}, {1, 3}, {2, 3, 4}, {3, 4}, {1, 2, 4}, {1, 4}, {2, 4, 5}]
print("P6 s=5", check_periodic(P6, 5), "s=6", check_periodic(P6, 6))
print("P12 s=10", check_periodic(P12, 10), "s=11", check_periodic(P12, 11))
P3 = [{1, 2}, {1, 3}, {2, 3}]
P2 = [{1}, {2}]
print("P3 s=2", check_periodic(P3, 2), "P2 s=1", check_periodic(P2, 1))

# Figure 3: two periods of P6, rows k=1..4, columns i=1..12
lines = []
for i in range(12):
    for k in range(1, 5):
        x, yy = 0.55 * i, 0.45 * (4 - k)
        if k in P6[i % 6]:
            lines.append(r"\fill (%.2f,%.2f) circle (2.6pt);" % (x, yy))
        else:
            lines.append(r"\draw (%.2f,%.2f) circle (2.6pt);" % (x, yy))
    lines.append(r"\node[font=\scriptsize] at (%.2f,%.2f) {%d};" % (0.55 * i, -0.45, i + 1))
for k in range(1, 5):
    lines.append(r"\node[font=\scriptsize] at (%.2f,%.2f) {%d};" % (-0.5, 0.45 * (4 - k), k))
lines.append(r"\draw[dashed] (%.3f,-0.25) -- (%.3f,1.6);" % (0.55 * 5.5, 0.55 * 5.5))
open("figures/fig-seq.tex", "w").write("\n".join(lines) + "\n")

# every generated line must occur verbatim in the paper
tex = open("ha05.tex").read()
for f in ("fig-s37.tex", "fig-grid.tex", "fig-seq.tex"):
    gen = open("figures/" + f).read().splitlines()
    print(f, "lines", len(gen), "found verbatim in ha05.tex", sum(l in tex for l in gen))
