"""sequences.py: (m,s)-sequences: S_1..S_H subsets of [m], S_i not subset of S_j for 0 < j-i <= s.
mode lin m s H      -> SAT/UNSAT for a linear sequence of length H (prints a verified witness)
mode cyc m s p      -> SAT/UNSAT for a period-p sequence (cyclic indices), requires s < p
mode maxlin m s     -> largest H with a linear sequence (increasing H until UNSAT)
mode dfs m s        -> independent exhaustive DFS for the longest linear sequence (small cases)
"""
import sys
import time
from pysat.solvers import Cadical153
from pysat.card import CardEnc


def build(m, s, H, cyclic):
    top = [H * m]
    x = lambda i, e: i * m + e + 1
    cl = []

    def new():
        top[0] += 1
        return top[0]
    for i in range(H):
        for d in range(1, s + 1):
            j = i + d
            if j >= H:
                if not cyclic:
                    continue
                j %= H
            # exists e: x[i][e] and not x[j][e]
            ys = []
            for e in range(m):
                y = new()
                cl.append([-y, x(i, e)])
                cl.append([-y, -x(j, e)])
                ys.append(y)
            cl.append(ys)
    return cl, x


def solve(m, s, H, cyclic):
    cl, x = build(m, s, H, cyclic)
    sv = Cadical153(bootstrap_with=cl)
    r = sv.solve()
    S = None
    if r:
        mod = set(v for v in sv.get_model() if v > 0)
        S = [frozenset(e + 1 for e in range(m) if x(i, e) in mod) for i in range(H)]
        # verify
        for i in range(H):
            for d in range(1, s + 1):
                j = i + d
                if j >= H:
                    if not cyclic:
                        continue
                    j %= H
                assert not S[i] <= S[j]
    sv.delete()
    return r, S


def dfs_longest(m, s):
    subsets = [frozenset(e + 1 for e in range(m) if b >> e & 1) for b in range(1 << m)]
    # longest sequence: memoised search on the window of the last s sets
    from functools import lru_cache

    @lru_cache(maxsize=None)
    def g(window):
        r = 0
        for T in subsets:
            if all(not (A <= T) for A in window):
                w = (window + (T,))[-s:]
                r = max(r, 1 + g(w))
        return r
    return g(())


if __name__ == "__main__":
    mode = sys.argv[1]
    t0 = time.time()
    if mode in ("lin", "cyc"):
        m, s, H = map(int, sys.argv[2:5])
        r, S = solve(m, s, H, mode == "cyc")
        print(mode, m, s, H, "SAT" if r else "UNSAT", [sorted(T) for T in S] if S else "")
    elif mode == "maxlin":
        m, s = map(int, sys.argv[2:4])
        H = 1
        last = None
        while True:
            r, S = solve(m, s, H, False)
            if not r:
                break
            last = S
            H += 1
        print("maxlin", m, s, "H =", H - 1, [sorted(T) for T in last])
    elif mode == "dfs":
        m, s = map(int, sys.argv[2:4])
        sys.setrecursionlimit(100000)
        print("dfs", m, s, "longest =", dfs_longest(m, s))
    print("time %.1f s" % (time.time() - t0))
