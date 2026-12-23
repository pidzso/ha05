"""t40_core.py: for the 40-element order of Remark 3.1 (the target, read from orders/t40.txt), a vertex-minimal set
of critical pairs whose 2-cycle conflict graph is not 3-colourable (greedy deletion in the order of the pairs),
plus induced k+1 and 2+2 checks for the target, grid15 and controls. Usage: python t40_core.py"""
import sys
import itertools
from pysat.solvers import Cadical153

TARGET = [tuple(int(v) for v in line.split()) for line in open("orders/t40.txt") if line.strip() and not line.startswith("#")]


def grid(lo, hi, lens):
    return [(a, a + l) for a in range(lo, hi + 1) for l in lens if a + l <= hi]


def rel(iv):
    n = len(iv)
    lt = [[iv[i][1] < iv[j][0] for j in range(n)] for i in range(n)]
    return n, lt


def max_k_plus_1(iv):
    n, lt = rel(iv)
    best = 0
    order = sorted(range(n), key=lambda v: iv[v])
    for z in range(n):
        S = [v for v in order if v != z and not lt[v][z] and not lt[z][v]]
        L = {}
        for v in S:  # sorted by left endpoint is a linear extension
            L[v] = 1 + max([L[u] for u in S if u in L and lt[u][v]], default=0)
        best = max(best, max(L.values(), default=0))
    return best


def has_22(iv):
    n, lt = rel(iv)
    inc = lambda i, j: i != j and not lt[i][j] and not lt[j][i]
    for a, x, b, y in itertools.permutations(range(n), 4):
        if lt[a][x] and lt[b][y] and inc(a, b) and inc(a, y) and inc(x, b) and inc(x, y):
            return True
    return False


def colourable(m, edges, verts, t=3):
    vs = sorted(verts)
    idx = {v: k for k, v in enumerate(vs)}
    var = lambda v, c: idx[v] * t + c + 1
    cnf = [[var(v, c) for c in range(t)] for v in vs]
    for (i, j) in edges:
        if i in idx and j in idx:
            for c in range(t):
                cnf.append([-var(i, c), -var(j, c)])
    with Cadical153(bootstrap_with=cnf) as s:
        return s.solve()


def main():
    for name, iv in [("target", TARGET), ("grid15", grid(1, 36, [1, 5])), ("kezdy51", grid(1, 30, [1, 8])), ("unit", grid(1, 40, [4]))]:
        print(name, "n", len(iv), "max k with induced k+1:", max_k_plus_1(iv), "2+2:", has_22(iv) if len(iv) <= 45 else "skipped")
    n, lt = rel(TARGET)
    le = [[i == j or lt[i][j] for j in range(n)] for i in range(n)]
    inc = lambda i, j: i != j and not lt[i][j] and not lt[j][i]
    crit = [(a, b) for a in range(n) for b in range(n) if inc(a, b) and all(not (lt[z][a] and not lt[z][b]) and not (lt[b][z] and not lt[a][z]) for z in range(n))]
    m = len(crit)
    edges = [(i, j) for i in range(m) for j in range(i + 1, m) if le[crit[i][0]][crit[j][1]] and le[crit[j][0]][crit[i][1]]]
    print("critical pairs", m, "2-cycle edges", len(edges))
    assert not colourable(m, edges, set(range(m)))
    core = set(range(m))
    for v in range(m):
        if not colourable(m, edges, core - {v}):
            core -= {v}
    E = [(i, j) for (i, j) in edges if i in core and j in core]
    # edge-minimal too
    Emin = list(E)
    for e in list(E):
        trial = [f for f in Emin if f != e]
        if not colourable(m, trial, core):
            Emin = trial
    lab = lambda v: f"[{TARGET[v][0]},{TARGET[v][1]}]"
    print("vertex-minimal 4-chromatic core:", len(core), "critical pairs,", len(E), "edges; edge-minimal:", len(Emin))
    for i in sorted(core):
        print(" pair", i, "(", lab(crit[i][0]), ",", lab(crit[i][1]), ")")
    for (i, j) in Emin:
        print(" edge", i, j)
    els = sorted({x for i in core for x in crit[i]}, key=lambda v: TARGET[v])
    print("elements involved:", len(els), " ".join(lab(v) for v in els))


main()
