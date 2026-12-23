/-
Grids.lean: exact counting and arithmetic statements of "Interval orders with interval lengths between 1 and t: four-dimensional examples and dimension bounds" (Sections 1, 3, 4, 5 and 6), checked by evaluation.

What is formalized:
* `grid N L` lists the intervals [xi, xi + lambda] of the grid G(N, L): integers xi >= 0,
  lambda in L, xi + lambda <= N (`mem_grid`); the list has no repetitions.
* `theoremB_sizes`: G(91,{8,10}), G(120,{10,12}), G(144,{12,14}), G(168,{14,16}) have 166, 220,
  264, 308 elements; G(30,{3,6}) has 53, G(12,{4,6}) has 16, I(0,10) has 66 and
  I(0,11) = G(11,{0,...,11}) has 78; Kezdy's order of the intervals of lengths 1 and 8 with integer
  endpoints in [1,30] has 51 elements.
* `theoremB_ratios`, `grid_in_C`: the ratios (p+2)/p are 5/4, 6/5, 7/6, 8/7, and every element of
  G(N, {p, p+2}) divided by p has length in [1, (p+2)/p]; hence the interval order of the grid,
  represented by these scaled intervals, lies in C((p+2)/p) and in C(t) for every t >= (p+2)/p.
* `T40_in_grid`: the 40 intervals of Remark 3.1 are distinct intervals of G(30,{3,6}).
* `census_rows`: in Table 3 the three dimension columns add up to the number of orders without
  twins, for n = 1, ..., 12.
* `binomials`: C(4,2) - 1 = 5, C(5,2) - 1 = 9 < 10, C(6,3) - 1 = 19 (Proposition 6.4(a) and
  Corollary 6.6).
* `corC_arith`: the arithmetic of Corollary 6.7: q = ceil(log_rho t) and the bounds
  D(rho) + 2 ceil(lg q) for (rho, t) = (5, 25), (10, 100), (5, 625), (10, 10^4).
* `clg_spec`, `table4_compare`: with clg n the least k with n <= 2^k (checked to be ceil(lg n),
  2^(k-1) < n <= 2^k, for 2 <= n <= 100): for every integer n = ceil t with 3 <= n <= 100, the upper bound of Table 4
  (5 for n <= 5, 6 for n <= 10, 7 for n <= 25, 8 for n <= 100) is at most 3 + ceil(lg n), the
  bound of Proposition 6.8, with strict inequality exactly for n in {5} and the ranges 9..10,
  17..25, 33..100, as stated after Table 4; and 3 + ceil(lg 2) = 4.

Not formalized: the dimensions of the grids (computer-assisted, Theorem B and Proposition 4.1)
and the census counts themselves (Theorem C).
-/
import Mathlib

set_option Elab.async false

namespace HA05G

/-- The intervals of the grid G(N, L), as pairs (left end, right end). -/
def grid (N : Nat) (L : List Nat) : List (Prod Nat Nat) :=
  (List.range (N + 1)).flatMap (fun xi => (L.filter (fun lam => xi + lam <= N)).map
    (fun lam => (xi, xi + lam)))

theorem mem_grid (N : Nat) (L : List Nat) (a b : Nat) :
    Membership.mem (grid N L) (a, b) <->
      exists lam, Membership.mem L lam /\ b = a + lam /\ a + lam <= N := by
  simp only [grid, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  . intro h
    cases h with
    | intro xi h =>
      cases h.2 with
      | intro lam h2 =>
        have e1 := h2.2.1
        have e2 := h2.2.2
        have e3 := h2.1.2
        exact Exists.intro lam (And.intro h2.1.1 (And.intro (by omega) (by omega)))
  . intro h
    cases h with
    | intro lam h =>
      have e1 := h.2.1
      have e2 := h.2.2
      exact Exists.intro a (And.intro (by omega) (Exists.intro lam
        (And.intro (And.intro h.1 e2) (And.intro rfl e1.symm))))

/-- The order I(0, n) of all closed intervals with integer endpoints in [0, n], degenerate ones
included. -/
def Iall (n : Nat) : List (Prod Nat Nat) := grid n (List.range (n + 1))

/-- Kezdy's order: intervals [a, b] with integers 1 <= a <= b <= 30 and b - a in {1, 8}. -/
def kezdy : List (Prod Nat Nat) :=
  ((List.range 31).flatMap (fun a => (List.range 31).map (fun b => (a, b)))).filter
    (fun p => 1 <= p.1 && p.1 <= p.2 && (p.2 - p.1 == 1 || p.2 - p.1 == 8))

/-- Theorem B and Sections 1 and 3: sizes of the grids and of the other orders named. -/
theorem theoremB_sizes :
    (grid 91 [8, 10]).length = 166 /\ (grid 120 [10, 12]).length = 220 /\
    (grid 144 [12, 14]).length = 264 /\ (grid 168 [14, 16]).length = 308 /\
    (grid 30 [3, 6]).length = 53 /\ (grid 12 [4, 6]).length = 16 /\
    (Iall 10).length = 66 /\ (Iall 11).length = 78 /\ kezdy.length = 51 := by
  decide +kernel

/-- A list of pairs with entries below 1000 whose codes 1000 a + b strictly increase has no
repetitions. -/
theorem nodup_of_chain (l : List (Prod Nat Nat))
    (h : List.IsChain (fun a b : Nat => a < b) (l.map (fun p => p.1 * 1000 + p.2))) : l.Nodup :=
  List.Nodup.of_map _ (List.isChain_iff_pairwise.1 h).nodup

/-- The lists of intervals have no repetitions, so their lengths count distinct intervals. -/
theorem grids_nodup :
    (grid 91 [8, 10]).Nodup /\ (grid 120 [10, 12]).Nodup /\ (grid 144 [12, 14]).Nodup /\
    (grid 168 [14, 16]).Nodup /\ (grid 30 [3, 6]).Nodup /\ (grid 12 [4, 6]).Nodup /\
    (Iall 10).Nodup /\ (Iall 11).Nodup /\ kezdy.Nodup := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ ?_))))))) <;> exact nodup_of_chain _ (by decide +kernel)

/-- Theorem B: the length ratios (p + 2)/p for p = 8, 10, 12, 14. -/
theorem theoremB_ratios :
    ((10 : Real) / 8 = 5 / 4) /\ ((12 : Real) / 10 = 6 / 5) /\ ((14 : Real) / 12 = 7 / 6) /\
    ((16 : Real) / 14 = 8 / 7) := by
  norm_num

/-- The interval order of the grid G(N, {p, p+2}) with each interval divided by p lies in C(t) for
every t >= (p + 2)/p: the scaled intervals have lengths in [1, t], and they represent the order
`a < b iff right end of a < left end of b` of the grid (scaling by 1/p > 0 does not change it). -/
theorem grid_in_C (N p : Nat) (hp : 0 < p) (t : Real) (ht : ((p : Real) + 2) / p <= t) :
    (forall q, Membership.mem (grid N [p, p + 2]) q ->
      1 <= (q.2 : Real) / p - (q.1 : Real) / p /\ (q.2 : Real) / p - (q.1 : Real) / p <= t) /\
    (forall q q' : Prod Nat Nat, q.2 < q'.1 <-> (q.2 : Real) / p < (q'.1 : Real) / p) := by
  have hp' : (0 : Real) < p := by exact_mod_cast hp
  refine And.intro ?_ ?_
  . intro q hq
    have hq' : Membership.mem (grid N [p, p + 2]) (q.1, q.2) := hq
    rw [mem_grid] at hq'
    cases hq' with
    | intro lam hq' =>
    have hl := hq'.1
    have hb := hq'.2.1
    have hlen : (q.2 : Real) / p - (q.1 : Real) / p = (lam : Real) / p := by
      rw [hb]; push_cast; ring
    rw [hlen]
    have h1 : (1 : Real) <= ((p : Real) + 2) / p := (one_le_div hp').2 (by linarith)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h | h
    . rw [h, div_self (ne_of_gt hp')]
      exact And.intro le_rfl (by linarith)
    . rw [h]
      push_cast
      exact And.intro h1 ht
  . intro q q'
    rw [div_lt_div_iff_of_pos_right hp']
    exact Nat.cast_lt.symm

/-- The 40 intervals of Remark 3.1. -/
def T40 : List (Prod Nat Nat) :=
  [(1, 4), (2, 5), (3, 6), (4, 10), (5, 8), (5, 11), (6, 9), (6, 12), (8, 11), (8, 14), (9, 12),
    (9, 15), (10, 13), (10, 16), (11, 14), (11, 17), (12, 15), (12, 18), (13, 16), (13, 19),
    (14, 17), (14, 20), (15, 18), (15, 21), (16, 19), (16, 22), (17, 20), (18, 21), (18, 24),
    (19, 22), (19, 25), (20, 23), (20, 26), (21, 24), (22, 25), (23, 26), (24, 27), (25, 28),
    (26, 29), (27, 30)]

theorem T40_in_grid : T40.length = 40 /\ T40.Nodup /\
    (forall q, Membership.mem T40 q -> Membership.mem (grid 30 [3, 6]) q) := by
  decide +kernel

/-- Table 3: rows (n, orders without twins, dimension 1, dimension 2, dimension 3). -/
def census : List (List Nat) :=
  [[1, 1, 1, 0, 0], [2, 1, 1, 0, 0], [3, 2, 1, 1, 0], [4, 5, 1, 4, 0], [5, 16, 1, 15, 0],
    [6, 61, 1, 60, 0], [7, 271, 1, 264, 6], [8, 1372, 1, 1263, 108], [9, 7795, 1, 6452, 1342],
    [10, 49093, 1, 34663, 14429], [11, 339386, 1, 193693, 145692],
    [12, 2554596, 1, 1116953, 1437642]]

theorem census_rows : census.all (fun row => row.getD 1 0 == row.getD 2 0 + row.getD 3 0 + row.getD 4 0) = true := by
  decide +kernel

/-- Proposition 6.4(a) and Corollary 6.6: the binomial coefficients used. -/
theorem binomials :
    Nat.choose 2 1 - 1 = 1 /\ Nat.choose 3 1 - 1 = 2 /\ Nat.choose 4 2 - 1 = 5 /\
    Nat.choose 5 2 - 1 = 9 /\ Nat.choose 6 3 - 1 = 19 := by
  decide

/-- Corollary 6.7: q = ceil(log_rho t) (q is the integer with rho^(q-1) < t <= rho^q), the value
ceil(lg q) (2^(c-1) < q <= 2^c), and the bound D(rho) + 2 ceil(lg q) with D(5) <= 5,
D(10) <= 6. -/
theorem corC_arith :
    (5 ^ 1 < 25 /\ 25 <= 5 ^ 2 /\ 2 ^ 0 < 2 /\ 2 <= 2 ^ 1 /\ 5 + 2 * 1 = 7) /\
    (10 ^ 1 < 100 /\ 100 <= 10 ^ 2 /\ 6 + 2 * 1 = 8) /\
    (5 ^ 3 < 625 /\ 625 <= 5 ^ 4 /\ 2 ^ 1 < 4 /\ 4 <= 2 ^ 2 /\ 5 + 2 * 2 = 9) /\
    (10 ^ 3 < 10 ^ 4 /\ 10 ^ 4 <= 10 ^ 4 /\ 6 + 2 * 2 = 10) := by
  decide +kernel

/-- ceil(lg n) by search: the least k <= n with n <= 2^k (n >= 1). -/
def clgAux (n : Nat) : Nat -> Nat -> Nat
  | 0, k => k
  | fuel + 1, k => if n <= 2 ^ k then k else clgAux n fuel (k + 1)

def clg (n : Nat) : Nat := clgAux n n 0

/-- `clg n` is ceil(lg n) for 2 <= n <= 100: 2^(clg n - 1) < n <= 2^(clg n). -/
theorem clg_spec : forall n : Fin 101, 2 <= n.val ->
    2 ^ (clg n.val - 1) < n.val /\ n.val <= 2 ^ clg n.val := by
  decide +kernel

/-- The upper bound of Table 4 for ceil t = n, 3 <= n <= 100 (Corollaries 6.6 and 6.7). -/
def ub (n : Nat) : Nat := if n <= 5 then 5 else if n <= 10 then 6 else if n <= 25 then 7 else 8

/-- The comparison stated after Table 4: the upper bounds are at most 3 + ceil(lg ceil t)
(Proposition 6.8), smaller exactly on (4,5], (8,10], (16,25], (32,100] and equal on (2,4], (5,8],
(10,16], (25,32]; for 1 < t <= 2 both are 4. -/
theorem table4_compare :
    (forall n : Fin 101, 3 <= n.val -> ub n.val <= 3 + clg n.val) /\
    (forall n : Fin 101, 3 <= n.val ->
      (ub n.val < 3 + clg n.val <->
        (n.val = 5 \/ (9 <= n.val /\ n.val <= 10) \/ (17 <= n.val /\ n.val <= 25) \/
          33 <= n.val))) /\
    3 + clg 2 = 4 := by
  decide +kernel

end HA05G

#print axioms HA05G.mem_grid
#print axioms HA05G.theoremB_sizes
#print axioms HA05G.grids_nodup
#print axioms HA05G.theoremB_ratios
#print axioms HA05G.grid_in_C
#print axioms HA05G.T40_in_grid
#print axioms HA05G.census_rows
#print axioms HA05G.binomials
#print axioms HA05G.corC_arith
#print axioms HA05G.clg_spec
#print axioms HA05G.table4_compare
