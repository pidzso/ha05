# Lean 4 formalization for "Interval orders with interval lengths between 1 and t: four-dimensional examples and dimension bounds" (ha05.tex)

Six independent Lean 4 files, each checked on its own against Mathlib:

- `P37.lean`: the order P37 of Theorem A as concrete data: membership in C(2), the realizer of Table 2 (dim P37 <= 4), the 201 critical pairs and the 723 edges of the graph Gamma, a proof that Gamma has no proper 3-colouring (a clausal refutation checked in the Lean kernel by a checker proved sound in the file), and dim P37 = 4 without hypothesis.
- `P37Del.lean`: the one-point deletions of Theorem A: dim (P37 - x) = 3 for each of the 37 elements x, unconditionally.
- `TheoremD.lean`: Theorem D for all finite interval orders, with Lemmas 2.2, 2.7, 6.1, 6.2, Proposition 6.4(a), Corollary 6.6, Corollary 6.9, and the step "no induced 3 + 1 implies dim <= 3" of Lemma 4.5.
- `Grids.lean`: exact counts and arithmetic: the sizes of the grids of Theorem B and of the other named orders, the length ratios, Remark 3.1's intervals, the row sums of Table 3, Corollary 6.7's arithmetic and the comparison stated after Table 4.
- `Ratio.lean`: Section 4: Lemma 4.4, Lemma 4.5 (no induced 3 + 1), both halves of Proposition 4.6 (the second with M = 1), and the sizes and arithmetic of the grids G(249,{24,26}) and G(39,{3,5}).
- `P249.lean`: the computed representation of G(249,{24,26}) with lengths in [1, 1034103/10^6] used in the proof of Theorem B, checked on all ordered pairs.

Statement numbers are those of the compiled paper (ha05.pdf). Every file ends with `#print axioms` for its main theorems; each depends on at most `propext`, `Classical.choice` and `Quot.sound`. The files contain no `sorry`, `admit`, new axiom or `native_decide`; finite checks use `decide +kernel`, which evaluates the decision procedure in the Lean kernel. The files are ASCII only.

## Shared definitions

The same definitions are repeated in each file that needs them (the files do not import each other).

- `IsLinExt lt L`: L is irreflexive, transitive and total on distinct elements, and contains lt (a linear extension of the strict order lt).
- `IsRealizer lt L` for `L : Fin k -> X -> X -> Prop`: every L i is a linear extension and `lt x y <-> forall i, L i x y` (the intersection of the k linear orders is exactly the order).
- `DimLE lt k`: there is a realizer of size k. The paper's dim P is the least such k, so "dim P <= k" is `DimLE lt k` and "dim P = k" is `DimLE lt k /\ forall j, j < k -> Not (DimLE lt j)`.
- `IsIntervalOrder lt` (TheoremD.lean): there are l, r : X -> Real with l x <= r x and `lt x y <-> r x < l y` (closed intervals, x below y iff its interval lies entirely to the left). `InC lt t`: the same with 1 <= r x - l x <= t for all x, the paper's class C(t).
- `HasChainPlusOne lt k`: a k-element chain w_0 < ... < w_(k-1) and an element z distinct from and incomparable to every w_i (an induced k + 1).
- In this Mathlib version, inclusion of finite sets is the order `<=` on `Finset`; the files write `S i <= S j` for "S_i is contained in S_j".

## What is proved

### P37.lean (namespace `HA05`)

Element i of Table 1 (i = 1, ..., 37) is `x : Fin 37` with `x.val = i - 1`; `lt37 x y` is `beta_x < alpha_y` with the integer endpoints of Table 1.

| Lean name | Paper | Literal statement |
|---|---|---|
| `P37_in_C2` | Theorem A, "P37 lies in C(2)" | there are l, r : Fin 37 -> Real with l x <= r x, 1 <= r x - l x <= 2 and `lt37 x y <-> r x < l y` (namely l = alpha/3, r = beta/3) |
| `P37_lengths` | Section 3, text before Table 1 | 23 intervals of length 3, 14 of length 6 before division by 3, all right ends <= 30 |
| `P37_in_grid` | Section 3 | every interval has length 3 or 6 and right end <= 30, and no two elements have the same interval (P37 is induced by distinct intervals of G(30,{3,6})) |
| `P37_realizer`, `P37_dimLE4` | Theorem A, Table 2 | the four rows of Table 2 are linear extensions of P37 and their intersection is P37; `DimLE lt37 4` |
| `mem_critList`, `critList_eq`, `crit_count` | Section 3, after the proof of Theorem A | `critList`, the pairs (a, b) of P37 filtered by `crit` (distinct, incomparable, Dn(a) in Dn(b), Up(b) in Up(a)), equals an explicit list of 201 pairs, has length 201 and no repetitions, and contains exactly the critical pairs |
| `gamma_edges` | same | the number of ordered pairs of critical pairs ((a,b),(a',b')) with a <= b' and a' <= b is 1446 = 2 * 723, and no critical pair is adjacent to itself |
| `P37_dim_ge4_of_gamma` | Theorem A, lower bound | IF `Not GammaThreeColourable` (no map from pairs to Fin 3 that differs on every two adjacent critical pairs) THEN `Not (DimLE lt37 k)` for every k <= 3 |
| `P37_dim_eq4_of_gamma` | Theorem A, dim P37 = 4 | under the same hypothesis: `DimLE lt37 4 /\ forall k < 4, Not (DimLE lt37 k)` |
| `Rup.chk_sound`, `Rup.chkEmpty_sound` | Section 7, the proof checker | soundness of the checker `Rup`: if `Rup.chkLines ls db id = true` and an assignment satisfies every clause stored in `db`, it satisfies every clause stored in `Rup.insLines ls db id`; if `Rup.chkEmpty db h = true`, no assignment satisfies every clause stored in `db` |
| `edgeList_eq` | Section 3, the graph Gamma | the list of pairs of positions i < j in `critData` whose critical pairs form an alternating cycle of length 2, computed from the definition, equals the explicit list `edgeData` of 723 pairs |
| `ok0`, ..., `ok43`, `okEmpty` | Section 7, the refutation | block k of 100 derived clauses passes the checker against the formula `gammaCnf` and the earlier blocks (`db k`); the hints `emptyHints` derive the empty clause from `db44` (each one kernel evaluation) |
| `gamma_not_three_colourable` | Section 3, "Gamma has none" | `Not GammaThreeColourable` |
| `P37_dim_ge4` | Theorem A, lower bound | `Not (DimLE lt37 k)` for every k <= 3 |
| `P37_dim_eq4` | Theorem A, dim P37 = 4 | `DimLE lt37 4 /\ forall k < 4, Not (DimLE lt37 k)` |

No hypothesis is left: `Not GammaThreeColourable` is proved. The formula `gammaCnf` is built in the file: one clause per vertex of Gamma (it has one of three colours), the unit clause "the first critical pair has colour 0" (no loss, by a permutation of the colours, which the proof carries out), and for each of the 723 edges of `edgeData` and each colour a clause that forbids the colour on both ends; these are the 603 = 201 * 3 variables and 2371 = 201 + 1 + 3 * 723 clauses of `certificates/p37-dim3.cnf`. A proper 3-colouring of Gamma gives an assignment that satisfies `gammaCnf`; the checker shows that no assignment does. The refutation is the Glucose proof `certificates/p37-dim3.drup` restricted to the 4381 derived clauses that drat-trim found to be needed, each with the hints (earlier clauses that become unit, in order) that drat-trim wrote in its LRAT output, 232380 hints in all, and the hints of the empty clause. A derived clause is a pair of natural numbers, the base-8192 digits of the first being its literals plus 1 and those of the second its hints; a literal is 2v for the variable v = 3i + c and 2v + 1 for its negation. Nothing in these data is trusted: every derived clause is re-derived by unit propagation along its hints in the Lean kernel, and a wrong entry makes one of the 45 checks fail (changing the sign of one literal of the first derived clause makes `ok0` fail; removing one edge from `edgeData` makes `edgeList_eq` fail). `gen_lean.py` in this folder writes the data from the formula and the LRAT file that drat-trim writes for `certificates/p37-dim3.drup` (commands in its header). The implication "a realizer of size at most 3 gives a proper 3-colouring of Gamma" (Corollary 2.4, the direction used for lower bounds) is proved.

### P37Del.lean (namespace `HA05Del`)

`ltDel x` is the order of P37 on the subtype of elements other than x.

| Lean name | Paper | Literal statement |
|---|---|---|
| `C1_C2_odd`, `C1_C2_cover` | (not in the paper) | two explicit closed walks of 7 incomparable pairs of P37, each pair forming an alternating cycle of length 2 with the next; their elements are disjoint, so every x is avoided by one of them |
| `delOK_all` | proof of Theorem A | for each x, three explicit lists (found by the colouring test of the package, not printed in the paper) list the other 36 labels, are linear extensions of P37 - x, and an element precedes another in all three only if it lies below it |
| `P37_delete_dim3` | Theorem A, "P37 - x has dimension 3 for every element x" | for every x : Fin 37: `DimLE (ltDel x) 3 /\ forall k < 3, Not (DimLE (ltDel x) k)` |

No hypothesis. The paper obtains dim (P37 - x) >= 3 from dim P37 = 4 and Hiraguchi's theorem; this file proves it directly from an odd closed walk of alternating 2-cycles, so it does not depend on the SAT result.

### TheoremD.lean (namespace `HA05D`)

`rank lt` is defined by well-founded recursion with `rank_eq`: rank x = 1 + max {rank z : z < x}, the maximum of the empty set being 0 (the identity of Section 2, Ranks); `height lt` is the largest rank.

| Lean name | Paper | Literal statement |
|---|---|---|
| `rank_eq`, `rank_eq_iff` | Section 2, Ranks | the identity above; for i >= 1, rank x = i iff rank x >= i and every z < x has rank < i (x is minimal among the elements not in A_1, ..., A_(i-1), the recursive definition of the ranking partition) |
| `lemma_noplus` | Lemma 2.7 | `InC lt t -> Not (HasChainPlusOne lt (ceil t + 2))`, for every real t |
| `lemma_ranks` | Lemma 6.1 | for a transitive well-founded lt on a finite set with no induced k + 1, k >= 2: rank x + (k - 1) <= rank y implies x < y (the paper assumes k >= 3) |
| `lemma_critrank` | Lemma 6.2 | for a critical pair (a, b), rank a <= rank b |
| `lemma_critical`, `lemma_critical_strict` | Lemma 2.2 | for a strict partial order on a finite set and K >= 1 linear extensions: `IsRealizer lt L <-> every critical pair (a, b) has some L i with L i b a` |
| `theoremD` | Theorem D | if `IsIntervalOrder lt`, m >= 1, `Not (HasChainPlusOne lt (s + 2))`, and S : Nat -> Finset (Fin m) satisfies `Not (S i <= S j)` whenever 1 <= i < j <= height lt and j - i <= s, then `DimLE lt (m + 1)` |
| `prop_g_a` | Proposition 6.4(a) | for every m there is S : Nat -> Finset (Fin m) with `Not (S i <= S j)` whenever i < j and j - i <= C(m, floor(m/2)) - 1 (an infinite (m, C(m, floor(m/2)) - 1)-sequence) |
| `seq45_ok`, `seq510_ok` | proof of Proposition 6.4(a) | the paper's periodic sequences of period 6 and 12 (labels shifted to 0, ..., m - 1) are an infinite (4,5)-sequence and an infinite (5,10)-sequence |
| `corollary_B` | Corollary 6.6 | if m >= 1, an infinite (m, s)-sequence exists and ceil t <= s, then `InC lt t -> DimLE lt (m + 1)` |
| `corB_5`, `corB_6`, `corB_7` | Corollary 6.6, particular cases | `InC lt t -> DimLE lt 5` for t <= 5; `DimLE lt 6` for t <= 10; `DimLE lt 7` for t <= 19 |
| `corD_3`, `corD_5` | Corollary 6.9 | `InC lt 3 -> height lt <= 10 -> DimLE lt 4`; `InC lt 5 -> height lt <= 8 -> DimLE lt 4` (with explicit (3,3)- and (3,5)-sequences of lengths 10 and 8) |
| `dim3_of_no31` | Lemma 4.5, "dim P <= 3" (via Theorem D with s = 1, m = 2, Remark 6.3) | `IsIntervalOrder lt -> Not (HasChainPlusOne lt 3) -> DimLE lt 3`, by `theoremD` with S_i = {0} for even i and {1} for odd i |

No hypotheses beyond the paper's. Differences in form, all in the direction of a stronger or equal statement: Theorem D does not assume s >= 1; Lemma 6.1 is proved for k >= 2; Lemma 2.2 assumes the family is nonempty (for an empty family the paper's statement fails on a one-element order, and the paper uses it only with nonempty families). The proof of Theorem D breaks ties between equal endpoints by a lexicographic key instead of a distinguishing representation, so Lemma 2.1 is not used.

### Grids.lean (namespace `HA05G`)

`grid N L` lists the intervals [xi, xi + lambda] with integers xi >= 0, lambda in L, xi + lambda <= N (`mem_grid` proves this description).

| Lean name | Paper | Literal statement |
|---|---|---|
| `theoremB_sizes`, `grids_nodup` | proof of Theorem B; Sections 1, 3 and 4 | G(91,{8,10}), G(120,{10,12}), G(144,{12,14}), G(168,{14,16}) have 166, 220, 264, 308 distinct intervals; G(30,{3,6}) 53; G(12,{4,6}) 16; I(0,10) 66; I(0,11) = G(11,{0,...,11}) 78; Kezdy's intervals of lengths 1 and 8 with integer endpoints in [1,30] number 51 |
| `theoremB_ratios` | proof of Theorem B | 10/8 = 5/4, 12/10 = 6/5, 14/12 = 7/6, 16/14 = 8/7 |
| `grid_in_C` | Section 1, Theorem B | for p > 0 and t >= (p+2)/p, every interval of G(N,{p,p+2}) divided by p has length in [1, t], and q.2 < q'.1 iff q.2/p < q'.1/p (the scaled intervals represent the grid order, so it lies in C(t)) |
| `T40_in_grid` | Remark 3.1 | the 40 listed intervals are distinct and all lie in G(30,{3,6}) |
| `census_rows` | Table 3 | in each row the counts of dimension 1, 2 and 3 add up to the number of orders without twins |
| `binomials` | Proposition 6.4(a), Corollary 6.6 | C(2,1) - 1 = 1, C(3,1) - 1 = 2, C(4,2) - 1 = 5, C(5,2) - 1 = 9, C(6,3) - 1 = 19 |
| `corC_arith` | Corollary 6.7 | the values q = 2, 2, 4, 4 of ceil(log_rho t) for (rho, t) = (5,25), (10,100), (5,625), (10,10^4), ceil(lg 2) = 1, ceil(lg 4) = 2, and 5 + 2 = 7, 6 + 2 = 8, 5 + 4 = 9, 6 + 4 = 10 |
| `clg_spec`, `table4_compare` | Table 4 and the paragraph after it | with clg n = ceil(lg n) (checked: 2^(clg n - 1) < n <= 2^(clg n) for 2 <= n <= 100): for every integer n = ceil t in [3, 100] the upper bound of Table 4 is at most 3 + clg n, strictly smaller exactly for n = 5, 9..10, 17..25, 33..100; and 3 + clg 2 = 4 |

No hypotheses. These are checks of the paper's numbers, not of the dimensions of the grids.

### Ratio.lean (namespace `HA05R`)

`Grid N p q` is the finite type of pairs (xi, b) with xi : Fin (N + 1), b : Bool and xi + glen p q b <= N, where glen p q false = p and glen p q true = q; the element (xi, b) is the interval [xi, xi + glen p q b] (`gleft`, `gright`), and `gridLt N p q x y` is `gright x < gleft y`. For p < q this is the paper's G(N,{p,q}): `grid_interval_inj` shows that distinct elements are distinct intervals. `QT W J` is `Fin W x Fin (J + 1) x Fin (J + 1)`, the triples (sigma, alpha, beta), and `Qlt W M J` is the paper's order: (sigma' : Int) - sigma > M, or (sigma' : Int) - sigma = M and alpha' > beta.

| Lean name | Paper | Literal statement |
|---|---|---|
| `grid_interval_inj` | definition of G(N, Lambda) | for p < q, two elements of `Grid N p q` with the same left and right ends are equal |
| `lem_slot` | Lemma 4.4 | for natural numbers p < q, every N and every real t with q/(p + 1) < t: `InC (gridLt N p q) t` |
| `lem_coarse` | Lemma 4.5, "P contains no induced 3 + 1" | for l, r : X -> Real, reals mu > 0 and lambda, if every l x and r x equals mu * k for an integer k, lambda <= r x - l x < lambda + 2 mu for all x, and `lt x y <-> r x < l y`, then `Not (HasChainPlusOne lt 3)` |
| `coarse_grid` | Lemma 4.5, case G(N,{p,p+1}) | for all natural numbers N, p: `Not (HasChainPlusOne (gridLt N p (p + 1)) 3)` |
| `Q_key` | proof of Proposition 4.6 | for integers with J < K and 0 <= alpha', beta <= J: K(sigma + M) + beta < K sigma' + alpha' iff sigma' - sigma > M, or sigma' - sigma = M and alpha' > beta |
| `prop_Q`, `Q_interval` | Proposition 4.6, first sentence | for natural numbers W, M, J with M >= 1 and every real t > 1: `InC (Qlt W M J) t`; and `IsIntervalOrder (Qlt W M J)` |
| `levels` | proof of Proposition 4.6, the numbers sigma | if `InC lt t` for every real t > 1, there is L : X -> Int with L x + 1 <= L y whenever lt x y, and L y <= L x + 1 whenever Not (lt x y) |
| `endpoint_ranks` | proof of Proposition 4.6, the numbers alpha and beta | if `lt x y <-> r x < l y` for real l, r, there are J and al, be : X -> Nat, bounded by J, with al injective and `lt x y <-> be x < al y` |
| `prop_Q_converse` | Proposition 4.6, second sentence, with M = 1 | for a relation lt on a finite type X: if `InC lt t` for every real t > 1, there are W, J and an injective f : X -> QT W J with `lt x y <-> Qlt W 1 J (f x) (f y)` for all x, y |
| `prop_Q_converse'` | Proposition 4.6, second sentence | the same with some M >= 1 in place of 1 |
| `grid_sizes` | proof of Theorem B; text after Proposition 4.1 | `Fintype.card (Grid 249 24 26) = 450` and `Fintype.card (Grid 39 3 5) = 72` |
| `theoremB_arith` | Theorem B, Proposition 4.1 | 1034103/1000000 < 26/25 (reals) and 10 * 24 + 9 = 249 |
| `slot_249` | text after the proof of Theorem B | for every real t > 26/25: `InC (gridLt 249 24 26) t` |

No hypotheses beyond the paper's. Differences in form, all in the direction of a stronger or equal statement: `lem_slot` assumes only p < q (the paper assumes 0 < p and N >= 1; neither is used); `coarse_grid` holds for all p and N (the paper states p >= 1, N >= 1). Proposition 4.6 needs M >= 1, as in the paper's definition of Q(W,M,J); for M = 0 and J >= 1 the relation is not irreflexive ((0, 1, 0) would lie below itself). The proof of `lem_slot` takes gamma (named g in the file) = (t(p + 1) - q)/(2q) in the paper's map; the proof of `prop_Q` takes K = J + 1 + ceil(J(1 + t)/(t - 1)) and divides by K M - J. The second half of Proposition 4.6 is proved in a stronger form (M = 1) and by another route than the paper's: with N = |X| + 1, one representation with lengths in [1, 1 + 1/N] is divided by 1 + 1/N; among the N shifts k/N one keeps every left endpoint at least 1/(N + 1) above the integer below it (each element excludes at most one shift), and the integer parts of the shifted left endpoints are the levels. The coordinates alpha, beta count the right endpoints to the left of the left and of the right endpoint, multiplied by |X| + 1, with an enumeration of X (values below |X|) added to alpha to make it injective and |X| added to beta. No linear programming, no rational solution and no distinguishing representation (Lemma 2.1) is used. The statement "dim G(N,{p,p+1}) <= 3" is the combination of `coarse_grid`, `lem_slot` (which gives an interval representation) and `dim3_of_no31` in TheoremD.lean; as the files do not import each other, it is not stated as one Lean theorem.

### P249.lean (namespace `HA05P`)

`Grid` and `gridLt` are defined as in Ratio.lean. The data are ten lists `A0`, ..., `A4` (intervals of length 24, by left end 0, ..., 225) and `B0`, ..., `B4` (length 26, left ends 0, ..., 223) of entries (a, b, L, R): the grid interval [a, b] is mapped to [L/10^6, R/10^6], with L, R the numerators of the accompanying representation file scaled to the common denominator 10^6. `lP x` and `rP x` are L/10^6 and R/10^6 of the entry of x.

| Lean name | Paper | Literal statement |
|---|---|---|
| `index_ok` | (data layout) | the two lists have 226 and 224 entries, and entry i is [i, i + 24], respectively [i, i + 26] |
| `lens_ok` | proof of Theorem B | every entry has L <= R and 10^6 <= R - L <= 1034103 |
| `pairs_0`, ..., `pairs_9`, `pairs_all` | proof of Theorem B, "checked in exact arithmetic on all ordered pairs" | for all 450 * 450 ordered pairs of entries e, f: b_e < a_f iff R_e < L_f (one kernel check per block of at most 50 entries e) |
| `P249_rep` | proof of Theorem B | for every x : `Grid 249 24 26`: lP x <= rP x, 1 <= rP x - lP x <= 1034103/1000000; and `gridLt 249 24 26 x y <-> rP x < lP y` for all x, y |
| `P249_in_C` | Theorem B, G(249,{24,26}) in C(t_0) | `InC (gridLt 249 24 26) (1034103 / 1000000)` |
| `P249_extremes` | proof of Theorem B, smallest length 1, largest t_0 | the image of [0, 24] has length 1 and that of [1, 25] has length 1034103/1000000 |

No hypotheses. The same representation file is checked in exact rational arithmetic by `representation_check.py` and `grid_graph_check.py` (rows of `README.md`). Changing one entry so that one pair disagrees makes `pairs_0` fail.

## Paper statement versus Lean statement

- Theorem A (P37 in C(2)): paper "P37 lies in C(2)"; Lean `P37_in_C2`, a representation by real intervals with lengths in [1, 2] that induces `lt37`. Match.
- Theorem A (dim P37 = 4): paper unconditional, resting on a computer proof; Lean `P37_dim_eq4`, unconditional (the refutation of the formula of Gamma is checked in the kernel). Match.
- Theorem A (deletions): paper "P37 - x has dimension 3 for every x"; Lean `P37_delete_dim3`, unconditional. Match.
- Theorem D: match, with s >= 1 dropped (stronger).
- Lemmas 2.2, 2.7, 6.1, 6.2, Proposition 6.4(a), Corollaries 6.6 (general form and the three particular cases) and 6.9: match, with the differences of form listed above.
- Theorem B (G(249,{24,26}) in C(t_0), t_0 = 1034103/10^6): paper "checked in exact arithmetic"; Lean `P249_in_C`. Match. The dimension statements of Theorem B are not formalized.
- Lemma 4.4: match, with the hypotheses 0 < p and N >= 1 dropped (stronger).
- Lemma 4.5: the statement about induced 3 + 1 matches (`lem_coarse`, `coarse_grid`); "dim P <= 3" is `dim3_of_no31` applied to it, in a separate file.
- Proposition 4.6: the first sentence matches (`prop_Q`, `Q_interval`); the converse is `prop_Q_converse'`, and `prop_Q_converse` is the stronger statement with M = 1. "Isomorphic to an induced subposet" is rendered as an injective map f with `lt x y <-> Qlt W M J (f x) (f y)`. The hypothesis is only that lt lies in C(t) for every t > 1 (which makes it an interval order).

## Not formalized

- Theorem B's dimension statements (the grids have dimension 4), Proposition 4.1 (least windows and the dimension of G(N,{2,4}) for N <= 80), the dimensions of the grids in Section 4 and of the orders Q(W,M,J) listed after Proposition 4.6, Theorem C and the census counts of Table 3, Remark 3.1's dimension claim: all computer-assisted (SAT solving and enumeration); only their sizes and arithmetic are checked here.
- The linear-programming representations of G(39,{3,5}) and P37 with lengths in [1, 1.208348] and [1, 1.400018] mentioned after Lemma 4.4.
- Proposition 4.2 (grids reach D(t); linear programming), Remark 4.3 (the orders R(W,J,Delta)), Lemma 2.1, Corollary 2.4 (only the implication from a realizer of size at most 3 to a proper 3-colouring of Gamma is proved, inside `P37_dim_ge4_of_gamma`), Theorem 2.3 (Trotter and Moore; only its easy direction for alternating cycles of length 2 is proved, `no_common_reverser` in `P37Del.lean`), Theorem 2.5 (Hiraguchi) and Lemma 2.6 (twins).
- Proposition 6.4(b) (the exact values of g and H; exhaustive search), Corollary 6.7 (it rests on Theorem 3.3 of Biro and Wan; only its arithmetic is checked), Proposition 6.8 (it rests on a theorem of Trotter and on the asymptotics of Furedi, Hajnal, Rodl and Trotter), Remarks 6.3 and 6.5, and Table 4's column for the bound of Biro and Wan.

## Versions

- Lean 4.36.0 (`leanprover/lean4:v4.36.0`).
- Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## How to re-check

In a Lake project that depends on this Mathlib revision and has its compiled cache, put the six files in a folder `R/ha05/` of the project and run, from the project folder:

    lake env lean R/ha05/P37.lean
    lake env lean R/ha05/P37Del.lean
    lake env lean R/ha05/TheoremD.lean
    lake env lean R/ha05/Grids.lean
    lake env lean R/ha05/Ratio.lean
    lake env lean R/ha05/P249.lean

Each command exits with status 0 and prints only the `#print axioms` lines. Measured wall-clock times, including loading Mathlib: `P37.lean` 590 s in a Linux container with 8 GB, of which the 45 kernel checks of the refutation take about 7 minutes (each is a separate theorem so that the memory stays below 6 GB); `P37Del.lean` 306 s with a peak of about 3.6 GB, `TheoremD.lean` 43 s, `Grids.lean` 56 s, `Ratio.lean` 51 s, `P249.lean` 73 s.

## Files

- `P37.lean`, `P37Del.lean`, `TheoremD.lean`, `Grids.lean`, `Ratio.lean`, `P249.lean`: the Lean files.
- `gen_lean.py`: the program that writes the proof data of `P37.lean`.
- `README.md`: this file.
