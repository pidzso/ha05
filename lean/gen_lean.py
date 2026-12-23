# gen_lean.py: writes the data definitions of lean/P37.lean
# (edgeData, pc0, ..., pc43, emptyHints) from the shipped formula certificates/p37-dim3.cnf and
# the LRAT file that drat-trim writes for the shipped proof certificates/p37-dim3.drup:
#   drat-trim certificates/p37-dim3.cnf certificates/p37-dim3.drup -L p37-dim3.lrat
#   python lean/gen_lean.py certificates/p37-dim3.cnf p37-dim3.lrat data.lean 100
# (strip carriage returns from the two certificate files first). The lines "def db<k+1> ...",
# "theorem ok<k> ...", "theorem step<k> ..." and "have h<k+1> := step<k> tau h<k>" of P37.lean
# follow one pattern for k = 0, ..., 43 and were written by a loop; they are not produced here.
# Clause numbers are those of the order in which P37.lean builds the formula:
#   1..201   vertex clauses, vertex i (0-based) -> i+1
#   202      the unit clause "pair 0 has colour 0"
#   203..    edge clauses, for i < j adjacent in increasing (i, j), colours 0, 1, 2
# then the derived clauses in the order of the LRAT file, numbered from 2372 (deletion lines of
# the LRAT file are dropped). Literal code: variable v (0-based, v = 3 i + c) positive -> 2 v,
# negative -> 2 v + 1. A derived clause is a pair (c, h): the base-8192 digits of c, least
# significant first, are the literal codes plus 1; those of h are the hints.
import sys
cnf_path, lrat_path, out_path = sys.argv[1:4]
B = 8192
clauses = []
for line in open(cnf_path):
    t = line.split()
    if not t or t[0] in ('p', 'c'): continue
    clauses.append(tuple(int(x) for x in t[:-1]))
nv = 201
def lean_id_map():
    edges = sorted({((-c[0]-1)//3, (-c[1]-1)//3) if (-c[0]-1)//3 < (-c[1]-1)//3 else ((-c[1]-1)//3, (-c[0]-1)//3)
                    for c in clauses if len(c) == 2})
    order = [tuple(3*i+k+1 for k in range(3)) for i in range(nv)] + [(1,)]
    for (i, j) in edges:
        for k in range(3):
            order.append((-(3*i+k+1), -(3*j+k+1)))
    key = lambda c: tuple(sorted(c))
    pos = {}
    for n, c in enumerate(order, 1):
        assert key(c) not in pos
        pos[key(c)] = n
    assert len(order) == len(clauses) == 2371, (len(order), len(clauses))
    return {n: pos[key(c)] for n, c in enumerate(clauses, 1)}, len(edges)
idmap, nedges = lean_id_map()
assert sorted(idmap.values()) == list(range(1, 2372))
code = lambda l: 2*(abs(l)-1) + (1 if l < 0 else 0)
edges = sorted({tuple(sorted(((-c[0]-1)//3, (-c[1]-1)//3))) for c in clauses if len(c) == 2})
nxt = 2372
rows = []
tot = 0
empty_h = None
for line in open(lrat_path):
    t = line.split()
    if not t or t[1] == 'd': continue
    z = t.index('0')
    ls = [int(x) for x in t[1:z]]
    hints = [int(x) for x in t[z+1:-1]]
    assert all(h > 0 for h in hints)
    hints = [idmap[h] for h in hints]
    idmap[int(t[0])] = nxt; nxt += 1
    assert len(ls) <= 64 and len(hints) <= 256 and all(0 < h < B for h in hints)
    hn = sum(d * B**e for e, d in enumerate(hints))
    tot += len(hints)
    if not ls:
        empty_h = hn; break
    cn = sum((code(l)+1) * B**e for e, l in enumerate(ls))
    rows.append((cn, hn))
assert empty_h is not None
CH = int(sys.argv[4]) if len(sys.argv) > 4 else 100
nch = (len(rows) + CH - 1)//CH
with open(out_path, 'w') as f:
    f.write('/-- The 723 edges of Gamma as pairs of positions in `critData`. -/\n')
    f.write('def edgeData : List (Prod Nat Nat) := [\n')
    es = ['(%d, %d)' % e for e in edges]
    f.write(',\n'.join('  ' + ', '.join(es[i:i+8]) for i in range(0, len(es), 8)) + ']\n\n')
    f.write('''/-! The refutation: %d derived clauses in %d blocks, then the hints of the empty clause. Each
entry is (clause, hints) in the coding of `Rup.lits` and `Rup.digits`. The data come from the
proof `certificates/p37-dim3.drup`, with the hints computed by drat-trim; the checker does not
trust them. -/\n\n''' % (len(rows), nch))
    for c in range(nch):
        f.write('def pc%d : List (Prod Nat Nat) := [\n' % c)
        f.write(',\n'.join('  (%d, %d)' % r for r in rows[c*CH:(c+1)*CH]))
        f.write(']\n\n')
    f.write('def emptyHints : Nat := %d\n' % empty_h)
print('edges', len(edges), 'lemmas', len(rows), 'hints', tot, 'chunks', nch)
open(out_path + '.n', 'w').write(str(nch))
