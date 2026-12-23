"""certificate.py: dim(P) <= t test by colouring critical pairs, with lazily generated alternating-cycle nogoods.

Encoding (shares nothing with order-variable SAT or CP-SAT positions): variable x[i][c] = critical pair i gets colour c.
Clauses: every pair gets some colour; pair 0 gets colour 0 (colour symmetry); for each alternating cycle
(a_1,b_1),...,(a_k,b_k) found (a_j <= b_{j+1} in P, indices cyclic), and each colour c, not all x[j][c].
Theorem (Trotter 1992, Ch.1): a set of incomparable pairs is reversible iff it contains no alternating cycle;
dim(P) <= t iff the critical pairs split into t reversible sets. So UNSAT of the final CNF proves dim(P) > t,
given that every nogood is a genuine alternating cycle (re-checked below from the definition).
On UNSAT it writes <outprefix>.cnf (the final formula) and <outprefix>.drup (a Glucose 4 refutation in DRUP format);
on SAT it writes <outprefix>-realizer.txt (t linear extensions, bottom to top, as intervals).
Instances: p37 and t40 (read from orders/p37.txt and orders/t40.txt), kezdy51, kezdy45, grid15, S<k>, unit.
Usage: python certificate.py <instance> <t> <outprefix>
"""
import sys
import time
from collections import deque
from pysat.solvers import Glucose4, Cadical153, Minisat22


def read_intervals(path):
    return [tuple(int(v) for v in line.split()) for line in open(path) if line.strip() and not line.startswith("#")]


def grid(lo, hi, lens):
    return [(a, a + l) for a in range(lo, hi + 1) for l in lens if a + l <= hi]


def instance(name):
    if name in ("p37", "t40"):
        return read_intervals("orders/%s.txt" % name)
    if name == "kezdy51":
        return grid(1, 30, [1, 8])
    if name == "kezdy45":
        rm = {(8, 9), (9, 10), (10, 11), (20, 21), (21, 22), (22, 23)}
        return [x for x in grid(1, 30, [1, 8]) if x not in rm]
    if name == "grid15":
        return grid(1, 36, [1, 5])
    if name.startswith("S"):
        k = int(name[1:])
        return [(i, i) for i in range(2 * k)]
    if name == "unit":
        return grid(1, 40, [4])
    raise SystemExit("unknown instance")


def main():
    name, t, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    iv = instance(name)
    n = len(iv)
    lt = [[iv[i][1] < iv[j][0] for j in range(n)] for i in range(n)]  # closed intervals, strictly left
    if name.startswith("S"):  # standard example S_k: a_i < b_j iff i != j (iv only used for labels)
        k = n // 2
        lt = [[(i < k <= j and j - k != i) for j in range(n)] for i in range(n)]
    le = [[i == j or lt[i][j] for j in range(n)] for i in range(n)]
    inc = lambda i, j: i != j and not lt[i][j] and not lt[j][i]
    crit = []
    for a in range(n):
        for b in range(n):
            if inc(a, b) and all(not (lt[z][a] and not lt[z][b]) and not (lt[b][z] and not lt[a][z]) for z in range(n)):
                crit.append((a, b))
    m = len(crit)
    var = lambda i, c: i * t + c + 1
    base = [[var(i, c) for c in range(t)] for i in range(m)] + [[var(0, 0)]]
    nogoods = set()
    # all alternating 2-cycles up front
    for i in range(m):
        for j in range(i + 1, m):
            if le[crit[i][0]][crit[j][1]] and le[crit[j][0]][crit[i][1]]:
                nogoods.add((i, j))
    t0 = time.time()
    it = 0
    while True:
        it += 1
        cnf = base + [[-var(i, c) for i in ng] for ng in nogoods for c in range(t)]
        with Cadical153(bootstrap_with=cnf) as s:
            sat = s.solve()
            model = set(l for l in s.get_model() if l > 0) if sat else None
        if not sat:
            break
        new = 0
        exts = []
        for c in range(t):
            S = [i for i in range(m) if var(i, c) in model]
            # digraph: P edges x->y (x<y) plus b->a for (a,b) in S; find short cycles through reversed edges
            radj = {}
            for i in S:
                a, b = crit[i]
                radj.setdefault(b, []).append((a, i))
            found = []
            for i in S:
                a0, b0 = crit[i]
                # BFS from a0 back to b0 over alternating steps: from current top a, P-step to some b' with a <= b', then reversed edge b'->a'
                prev = {a0: None}
                q = deque([a0])
                hit = None
                while q and hit is None:
                    a = q.popleft()
                    for bb in range(n):
                        if not le[a][bb]:
                            continue
                        if bb == b0:
                            hit = a
                            break
                        for (a2, j) in radj.get(bb, []):
                            if a2 not in prev:
                                prev[a2] = (a, j)
                                q.append(a2)
                if hit is not None:
                    cyc = [i]
                    x = hit
                    while prev[x] is not None:
                        x, j = prev[x]
                        cyc.append(j)
                    key = tuple(sorted(set(cyc)))
                    if key not in nogoods:
                        found.append(key)
            if not found:
                exts.append(c)
            for k in found:
                if k not in nogoods:
                    nogoods.add(k)
                    new += 1
        if new == 0:
            # SAT and every colour class reversible: build and verify the realizer
            L = []
            for c in range(t):
                S = [i for i in range(m) if var(i, c) in model]
                succ = [[y for y in range(n) if lt[x][y]] for x in range(n)]
                for i in S:
                    a, b = crit[i]
                    succ[b].append(a)
                indeg = [0] * n
                for x in range(n):
                    for y in succ[x]:
                        indeg[y] += 1
                order, q = [], deque(sorted(x for x in range(n) if indeg[x] == 0))
                while q:
                    x = q.popleft(); order.append(x)
                    for y in succ[x]:
                        indeg[y] -= 1
                        if indeg[y] == 0:
                            q.append(y)
                assert len(order) == n
                L.append(order)
            pos = [{v: k for k, v in enumerate(l)} for l in L]
            for x in range(n):
                for y in range(n):
                    if lt[x][y]:
                        assert all(p[x] < p[y] for p in pos)
                    elif inc(x, y):
                        assert any(p[x] > p[y] for p in pos)
            print(f"{name}: n={n} crit={m} dim<={t}: SAT, realizer verified, iterations={it}, nogoods={len(nogoods)}, {time.time()-t0:.1f}s")
            with open(out + "-realizer.txt", "w") as f:
                for l in L:
                    f.write(" ".join(f"[{iv[v][0]},{iv[v][1]}]" for v in l) + "\n")
            return
    # UNSAT: re-verify every nogood is an alternating cycle in some cyclic order, independently of the BFS
    import itertools
    def is_alt_cycle(ng):
        pairs = [crit[i] for i in ng]
        k = len(pairs)
        # search a cyclic order with a_j <= b_{j+1}: Hamiltonian cycle in small digraph (k is small)
        if k > 9:
            return None
        for perm in itertools.permutations(range(1, k)):
            order = (0,) + perm
            if all(le[pairs[order[j]][0]][pairs[order[(j + 1) % k]][1]] for j in range(k)):
                return True
        return False
    bad = [ng for ng in nogoods if is_alt_cycle(ng) is False]
    unk = [ng for ng in nogoods if is_alt_cycle(ng) is None]
    cnf = base + [[-var(i, c) for i in ng] for ng in nogoods for c in range(t)]
    nv = m * t
    with open(out + ".cnf", "w") as f:
        f.write(f"p cnf {nv} {len(cnf)}\n")
        for cl in cnf:
            f.write(" ".join(map(str, cl)) + " 0\n")
    res = {}
    for S in (Glucose4, Minisat22, Cadical153):
        with S(bootstrap_with=cnf) as s:
            res[S.__name__] = s.solve()
    with Glucose4(bootstrap_with=cnf, with_proof=True) as s:
        assert not s.solve()
        proof = s.get_proof()
    with open(out + ".drup", "w") as f:
        for line in proof:
            f.write(line + "\n")
    sizes = sorted(len(ng) for ng in nogoods)
    print(f"{name}: n={n} crit={m} dim<={t}: UNSAT after {it} iterations, nogoods={len(nogoods)} (sizes min {sizes[0]} max {sizes[-1]}), "
          f"nogoods not alternating cycles={len(bad)}, unchecked(len>9)={len(unk)}, solvers={res}, proof lines={len(proof)}, {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
