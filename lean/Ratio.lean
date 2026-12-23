/-
Ratio.lean: Section 4 of "Interval orders with interval lengths between 1 and t: four-dimensional examples and dimension bounds"
(shorter length ratios): Lemma 4.4 (lem:slot), the first part of Lemma 4.5 (lem:coarse) and the
whole of Proposition 4.6 (prop:Q), with the counts and arithmetic used for Theorem B.

What is formalized:
* the definitions `IsIntervalOrder`, `InC` and `HasChainPlusOne`, repeated exactly as in
  TheoremD.lean;
* the grid G(N, {p, q}) as the finite type `Grid N p q` of pairs (xi, b), xi : Fin (N + 1), b : Bool,
  with xi + len b <= N, where len false = p and len true = q; the element (xi, b) stands for the
  interval [xi, xi + len b] (`gleft`, `gright`), distinct elements give distinct intervals when
  p < q (`grid_interval_inj`), and `gridLt x y` is `gright x < gleft y`;
* `lem_slot` (Lemma 4.4): for p < q, the grid order lies in C(t) for every real t > q/(p + 1), by
  the paper's map with parameter g > 0, scaled by 1/(p(1 + g) + 1), with g = (t(p + 1) - q)/(2q);
* `lem_coarse` (Lemma 4.5, first part): an interval representation with all endpoints in mu*Z,
  mu > 0, and all lengths in [lambda, lambda + 2 mu) has no induced 3 + 1; `coarse_grid`: the grid
  G(N, {p, p + 1}) has no induced 3 + 1;
* `prop_Q`, `Q_interval` (Proposition 4.6, first half): Q(W, M, J), M >= 1, lies in C(t) for every
  real t > 1, and is an interval order;
* `prop_Q_converse`, `prop_Q_converse'` (Proposition 4.6, second half): a strict order on a finite
  set that lies in C(t) for every real t > 1 has an injective map into some Q(W, 1, J) that
  preserves and reflects the order; so M = 1 suffices in the paper's statement. The proof uses one
  representation with lengths in [1, 1 + 1/(|X| + 1)] and integer parts (`levels`), not linear
  programming, and counts of endpoints (`endpoint_ranks`), not a distinguishing representation;
* `grid_sizes`, `theoremB_arith`, `slot_249`: G(249, {24, 26}) has 450 elements and G(39, {3, 5})
  has 72; 1034103/10^6 < 26/25 and 10 * 24 + 9 = 249; G(249, {24, 26}) lies in C(t) for every
  t > 26/25.

Not formalized here: dim <= 3 in Lemma 4.5 (the step from "no induced 3 + 1" to a realizer of size
3 is `dim3_of_no31` in TheoremD.lean; the files do not import each other). Not formalized at all:
the dimensions of the grids (Theorem B, Proposition 4.1), Proposition 4.2 and Remark 4.3.
-/
import Mathlib

set_option Elab.async false

namespace HA05R

/-! ### Interval orders, the classes C(t), induced chains plus a point (as in TheoremD.lean) -/

variable {X : Type*} [Fintype X]

/-- `lt` is an interval order: it has a representation by closed real intervals. -/
def IsIntervalOrder (lt : X -> X -> Prop) : Prop :=
  exists l r : X -> Real, (forall x, l x <= r x) /\ (forall x y, lt x y <-> r x < l y)

/-- `lt` lies in C(t): it has a representation by closed intervals with all lengths in [1, t]. -/
def InC (lt : X -> X -> Prop) (t : Real) : Prop :=
  exists l r : X -> Real, (forall x, 1 <= r x - l x /\ r x - l x <= t) /\
    (forall x y, lt x y <-> r x < l y)

/-- `lt` contains an induced `k + 1`: a chain `w_0 < ... < w_(k-1)` and an element `z` that is
distinct from and incomparable to every `w_i`. -/
def HasChainPlusOne (lt : X -> X -> Prop) (k : Nat) : Prop :=
  exists w : Fin k -> X, (forall i j : Fin k, i < j -> lt (w i) (w j)) /\
    exists z : X, forall i : Fin k, Ne z (w i) /\ Not (lt z (w i)) /\ Not (lt (w i) z)

/-! ### The grids G(N, {p, q}) -/

/-- The length of a grid element: `p` for `false`, `q` for `true`. -/
def glen (p q : Nat) (b : Bool) : Nat := if b then q else p

/-- The elements of G(N, {p, q}): pairs (xi, b) with 0 <= xi and xi + glen p q b <= N; the element
(xi, b) is the interval [xi, xi + glen p q b]. -/
abbrev Grid (N p q : Nat) : Type := {z : Prod (Fin (N + 1)) Bool // z.1.val + glen p q z.2 <= N}

/-- Left end of a grid interval. -/
def gleft {N p q : Nat} (x : Grid N p q) : Nat := x.1.1.val

/-- Right end of a grid interval. -/
def gright {N p q : Nat} (x : Grid N p q) : Nat := x.1.1.val + glen p q x.1.2

/-- The grid order: x < y iff the right end of x is smaller than the left end of y. -/
def gridLt (N p q : Nat) (x y : Grid N p q) : Prop := gright x < gleft y

/-- For p < q, distinct elements of `Grid N p q` are distinct intervals, so `Grid N p q` with
`gridLt` is the paper's G(N, {p, q}). -/
theorem grid_interval_inj (N p q : Nat) (hpq : p < q) (x y : Grid N p q)
    (hl : gleft x = gleft y) (hr : gright x = gright y) : x = y := by
  cases x with
  | mk zx hx =>
  cases y with
  | mk zy hy =>
  cases zx with
  | mk ax bx =>
  cases zy with
  | mk ay b_y =>
  simp only [gleft, gright] at hl hr
  have ha : ax = ay := Fin.ext hl
  subst ha
  have hb : bx = b_y := by
    cases bx <;> cases b_y <;> simp [glen] at hr <;> first | rfl | omega
  subst hb
  rfl

/-! ### Lemma 4.4 (lem:slot) -/

/-- The endpoint comparison of the proof of Lemma 4.4: with c > 1, a right endpoint u mapped to
u c + er (er in [1/2, 1]) lies left of a left endpoint v mapped to v c + el (el in [0, 1/2]) iff
u < v. -/
theorem slot_key (u v : Nat) (c er el : Real) (hc : 1 < c) (her1 : 1 / 2 <= er) (her2 : er <= 1)
    (hel1 : 0 <= el) (hel2 : el <= 1 / 2) :
    u < v <-> (u : Real) * c + er < (v : Real) * c + el := by
  constructor
  . intro h
    have h1 : (u : Real) + 1 <= v := by exact_mod_cast Nat.succ_le_of_lt h
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : Real) <= c)
    linarith
  . intro h
    by_contra hn
    have h1 : (v : Real) <= u := by exact_mod_cast Nat.le_of_not_lt hn
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : Real) <= c)
    linarith

/-- Right offset of the proof of Lemma 4.4: 1 for length p, 1/2 for length q. -/
noncomputable def eR (b : Bool) : Real := if b then 1 / 2 else 1

/-- Left offset of the proof of Lemma 4.4: 0 for length p, 1/2 for length q. -/
noncomputable def eL (b : Bool) : Real := if b then 1 / 2 else 0

theorem eR_bounds (b : Bool) : 1 / 2 <= eR b /\ eR b <= 1 := by
  cases b <;> simp [eR] <;> norm_num

theorem eL_bounds (b : Bool) : 0 <= eL b /\ eL b <= 1 / 2 := by
  cases b <;> simp [eL]

/-- The scaled lengths of the proof of Lemma 4.4: with c = 1 + g, s = p c + 1 and
q c <= t s, the image of an interval of length p has length 1 and that of length q has length
q c / s in [1, t]. -/
theorem slot_len (p q : Nat) (hpq : p < q) (g t : Real) (hg : 0 < g)
    (hkey : (q : Real) * (1 + g) <= t * (p * (1 + g) + 1)) (b : Bool) :
    1 <= ((glen p q b : Real) * (1 + g) + eR b - eL b) / (p * (1 + g) + 1) /\
      ((glen p q b : Real) * (1 + g) + eR b - eL b) / (p * (1 + g) + 1) <= t := by
  have hp0 : (0 : Real) <= p := Nat.cast_nonneg p
  have hq1 : (p : Real) + 1 <= q := by exact_mod_cast Nat.succ_le_of_lt hpq
  have hpg := mul_nonneg hp0 (by linarith : (0 : Real) <= 1 + g)
  have hs : (0 : Real) < p * (1 + g) + 1 := by linarith
  have ht1 : 1 <= t := by
    have := mul_le_mul_of_nonneg_right hq1 (by linarith : (0 : Real) <= 1 + g)
    by_contra hn
    have := mul_lt_mul_of_pos_right (not_le.1 hn) hs
    nlinarith
  have e2 : t = t * (p * (1 + g) + 1) / (p * (1 + g) + 1) := by field_simp
  cases b
  . simp only [glen, eR, eL, Bool.false_eq_true]
    simp only [ite_false]
    have e : ((p : Real) * (1 + g) + 1 - 0) = p * (1 + g) + 1 := by ring
    rw [e, div_self (ne_of_gt hs)]
    exact And.intro le_rfl ht1
  . simp only [glen, eR, eL]
    simp only [ite_true]
    have e : ((q : Real) * (1 + g) + 1 / 2 - 1 / 2) = q * (1 + g) := by ring
    rw [e]
    refine And.intro ?_ ?_
    . rw [one_le_div hs]
      have := mul_le_mul_of_nonneg_right hq1 (by linarith : (0 : Real) <= 1 + g)
      nlinarith
    . exact le_trans ((div_le_div_iff_of_pos_right hs).2 hkey) (le_of_eq e2.symm)

/-- The representation of the proof of Lemma 4.4 for a given g > 0: [xi, xi + p] is mapped to
[xi(1 + g), (xi + p)(1 + g) + 1] and [xi, xi + q] to [xi(1 + g) + 1/2, (xi + q)(1 + g) + 1/2], and
all endpoints are divided by p(1 + g) + 1. If q(1 + g) <= t(p(1 + g) + 1), the grid lies in C(t). -/
theorem slot_rep (N p q : Nat) (hpq : p < q) (g t : Real) (hg : 0 < g)
    (hkey : (q : Real) * (1 + g) <= t * (p * (1 + g) + 1)) : InC (gridLt N p q) t := by
  have hp0 : (0 : Real) <= p := Nat.cast_nonneg p
  have hpg := mul_nonneg hp0 (by linarith : (0 : Real) <= 1 + g)
  have hs : (0 : Real) < p * (1 + g) + 1 := by linarith
  refine Exists.intro (fun x => ((gleft x : Real) * (1 + g) + eL x.1.2) / (p * (1 + g) + 1)) ?_
  refine Exists.intro (fun x => ((gright x : Real) * (1 + g) + eR x.1.2) / (p * (1 + g) + 1)) ?_
  refine And.intro ?_ ?_
  . intro x
    have hrl : (gright x : Real) = (gleft x : Real) + glen p q x.1.2 := by
      simp only [gright, gleft]; push_cast; ring
    have e : ((gright x : Real) * (1 + g) + eR x.1.2) / (p * (1 + g) + 1) -
        ((gleft x : Real) * (1 + g) + eL x.1.2) / (p * (1 + g) + 1) =
        ((glen p q x.1.2 : Real) * (1 + g) + eR x.1.2 - eL x.1.2) / (p * (1 + g) + 1) := by
      rw [<- sub_div, hrl]
      ring
    show 1 <= ((gright x : Real) * (1 + g) + eR x.1.2) / (p * (1 + g) + 1) -
        ((gleft x : Real) * (1 + g) + eL x.1.2) / (p * (1 + g) + 1) /\
      ((gright x : Real) * (1 + g) + eR x.1.2) / (p * (1 + g) + 1) -
        ((gleft x : Real) * (1 + g) + eL x.1.2) / (p * (1 + g) + 1) <= t
    rw [e]
    exact slot_len p q hpq g t hg hkey x.1.2
  . intro x y
    show gright x < gleft y <-> _
    rw [div_lt_div_iff_of_pos_right hs]
    exact slot_key (gright x) (gleft y) (1 + g) (eR x.1.2) (eL y.1.2) (by linarith)
      (eR_bounds x.1.2).1 (eR_bounds x.1.2).2 (eL_bounds y.1.2).1 (eL_bounds y.1.2).2

/-- Lemma 4.4: for integers p < q and every N, the grid order G(N, {p, q}) lies in C(t) for every
real t > q/(p + 1). (The proof takes g = (t(p + 1) - q)/(2q).) -/
theorem lem_slot (N p q : Nat) (hpq : p < q) (t : Real) (ht : (q : Real) / ((p : Real) + 1) < t) :
    InC (gridLt N p q) t := by
  have hp0 : (0 : Real) <= p := Nat.cast_nonneg p
  have hq1 : (p : Real) + 1 <= q := by exact_mod_cast Nat.succ_le_of_lt hpq
  have hp1 : (0 : Real) < (p : Real) + 1 := by linarith
  have hq0 : (0 : Real) < q := by linarith
  have e1 : (q : Real) / ((p : Real) + 1) * ((p : Real) + 1) = q := by field_simp
  have htq : (q : Real) < t * ((p : Real) + 1) := by
    have := mul_lt_mul_of_pos_right ht hp1
    linarith
  have ht0 : 0 <= t := by nlinarith
  have hg : 0 < (t * ((p : Real) + 1) - q) / (2 * q) := div_pos (by linarith) (by linarith)
  have hgq : (t * ((p : Real) + 1) - q) / (2 * q) * q = (t * ((p : Real) + 1) - q) / 2 := by
    field_simp
  have htpg : 0 <= t * p * ((t * ((p : Real) + 1) - q) / (2 * q)) :=
    mul_nonneg (mul_nonneg ht0 hp0) hg.le
  apply slot_rep N p q hpq ((t * ((p : Real) + 1) - q) / (2 * q)) t hg
  linarith

/-! ### Lemma 4.5 (lem:coarse), first part -/

/-- Two endpoints in mu*Z with u < v satisfy u + mu <= v. -/
theorem gap_of_lattice (mu u v : Real) (hmu : 0 < mu) (hu : exists k : Int, u = mu * k)
    (hv : exists k : Int, v = mu * k) (h : u < v) : u + mu <= v := by
  cases hu with
  | intro k1 hk1 =>
  cases hv with
  | intro k2 hk2 =>
  rw [hk1, hk2] at h
  have h1 : (k1 : Real) < k2 := lt_of_mul_lt_mul_left h hmu.le
  have h2 : k1 < k2 := by exact_mod_cast h1
  have h3 : (k1 : Real) + 1 <= k2 := by exact_mod_cast Int.add_one_le_of_lt h2
  have h4 := mul_le_mul_of_nonneg_left h3 hmu.le
  rw [hk1, hk2]
  linarith

omit [Fintype X] in
/-- Lemma 4.5, first part: if `lt` is represented by intervals [l x, r x] whose endpoints all lie in
mu*Z (mu > 0) and whose lengths all lie in [lambda, lambda + 2 mu), then `lt` contains no induced
3 + 1. -/
theorem lem_coarse (lt : X -> X -> Prop) (l r : X -> Real) (mu lam : Real) (hmu : 0 < mu)
    (hl : forall x, exists k : Int, l x = mu * k) (hr : forall x, exists k : Int, r x = mu * k)
    (hlen : forall x, lam <= r x - l x /\ r x - l x < lam + 2 * mu)
    (hrep : forall x y, lt x y <-> r x < l y) : Not (HasChainPlusOne lt 3) := by
  intro h
  cases h with
  | intro w hw =>
  cases hw.2 with
  | intro z hz =>
  have hab := (hrep _ _).1 (hw.1 (0 : Fin 3) (1 : Fin 3) (by decide))
  have hbc := (hrep _ _).1 (hw.1 (1 : Fin 3) (2 : Fin 3) (by decide))
  have ha := (hz (0 : Fin 3)).2.2
  have hc := (hz (2 : Fin 3)).2.1
  rw [hrep] at ha hc
  have g1 := gap_of_lattice mu _ _ hmu (hr _) (hl _) hab
  have g2 := gap_of_lattice mu _ _ hmu (hr _) (hl _) hbc
  have l1 := (hlen (w 1)).1
  have l2 := (hlen z).2
  linarith [not_lt.1 ha, not_lt.1 hc]

/-- Lemma 4.5 for grids: G(N, {p, p + 1}) contains no induced 3 + 1 (mu = 1, lambda = p). -/
theorem coarse_grid (N p : Nat) : Not (HasChainPlusOne (gridLt N p (p + 1)) 3) := by
  refine lem_coarse (gridLt N p (p + 1)) (fun x => (gleft x : Real)) (fun x => (gright x : Real))
    1 p one_pos ?_ ?_ ?_ ?_
  . intro x
    exact Exists.intro (gleft x : Int) (by simp)
  . intro x
    exact Exists.intro (gright x : Int) (by simp)
  . intro x
    have hrl : (gright x : Real) - (gleft x : Real) = glen p (p + 1) x.1.2 := by
      simp only [gright, gleft]; push_cast; ring
    show p <= (gright x : Real) - (gleft x : Real) /\ (gright x : Real) - (gleft x : Real) < p + 2 * 1
    rw [hrl]
    cases x.1.2
    . simp only [glen, Bool.false_eq_true, ite_false]
      exact And.intro le_rfl (by linarith)
    . simp only [glen, ite_true]
      push_cast
      exact And.intro (by linarith) (by linarith)
  . intro x y
    exact Nat.cast_lt.symm

/-! ### Proposition 4.6 (prop:Q), first half -/

/-- The triples (sigma, alpha, beta) of Q(W, M, J): integers 0 <= sigma < W and
0 <= alpha, beta <= J. -/
abbrev QT (W J : Nat) : Type := Prod (Fin W) (Prod (Fin (J + 1)) (Fin (J + 1)))

/-- The order of Q(W, M, J): (sigma, alpha, beta) < (sigma', alpha', beta') iff
sigma' - sigma > M, or sigma' - sigma = M and alpha' > beta (differences taken in Int). -/
def Qlt (W M J : Nat) (x y : QT W J) : Prop :=
  ((y.1.val : Int) - x.1.val > M) \/
    ((y.1.val : Int) - x.1.val = M /\ y.2.1.val > x.2.2.val)

/-- The comparison of the proof of Proposition 4.6, in the integers: for J < K and
0 <= alpha', beta <= J, K(sigma + M) + beta < K sigma' + alpha' iff sigma' - sigma > M, or
sigma' - sigma = M and alpha' > beta. -/
theorem Q_key (K M J s s' a' b : Int) (hJK : J < K) (ha0 : 0 <= a') (haJ : a' <= J)
    (hb0 : 0 <= b) (hbJ : b <= J) :
    K * (s + M) + b < K * s' + a' <-> (s' - s > M \/ (s' - s = M /\ a' > b)) := by
  have hK : 0 <= K := by omega
  constructor
  . intro h
    rcases lt_trichotomy (s' - s) M with h1 | h1 | h1
    . exfalso
      have h2 := mul_le_mul_of_nonneg_left (show s' <= s + M - 1 by omega) hK
      have e : K * (s + M - 1) = K * (s + M) - K := by ring
      linarith
    . right
      refine And.intro h1 ?_
      have e : s' = s + M := by omega
      rw [e] at h
      show b < a'
      linarith
    . left
      exact h1
  . intro h
    rcases h with h1 | h1
    . have h2 := mul_le_mul_of_nonneg_left (show s + M + 1 <= s' by omega) hK
      have e : K * (s + M + 1) = K * (s + M) + K := by ring
      linarith
    . have e : s' = s + M := by omega
      rw [e]
      have : b < a' := h1.2
      linarith

/-- Proposition 4.6, first half: for M >= 1, Q(W, M, J) lies in C(t) for every real t > 1 (the
intervals [K sigma + alpha, K(sigma + M) + beta] with an integer K > J large enough, divided by
K M - J). -/
theorem prop_Q (W M J : Nat) (hM : 1 <= M) (t : Real) (ht : 1 < t) : InC (Qlt W M J) t := by
  -- K = J + 1 + ceil(J(1+t)/(t-1))
  have ht1 : (0 : Real) < t - 1 := by linarith
  have hJ0 : (0 : Real) <= J := Nat.cast_nonneg J
  have hc := Nat.le_ceil ((J : Real) * (1 + t) / (t - 1))
  have hKJ : (J : Real) < ((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Real) := by
    push_cast
    have : (0 : Real) <= (Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Real) := Nat.cast_nonneg _
    linarith
  have hKt : (J : Real) * (1 + t) <=
      ((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Real) * (t - 1) := by
    have e : (J : Real) * (1 + t) = (J : Real) * (1 + t) / (t - 1) * (t - 1) := by field_simp
    have h2 : (J : Real) * (1 + t) / (t - 1) <=
        ((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Real) := by
      push_cast
      linarith
    exact le_trans (le_of_eq e) (mul_le_mul_of_nonneg_right h2 ht1.le)
  have hM1 : (1 : Real) <= M := by exact_mod_cast hM
  have hK0 : (0 : Real) <= ((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Real) :=
    Nat.cast_nonneg _
  have hKM : ((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Real) <=
      ((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Real) * M := by
    have := mul_le_mul_of_nonneg_left hM1 hK0
    linarith
  have hs : (0 : Real) <
      ((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Real) * M - J := by
    linarith
  refine Exists.intro (fun x =>
    (((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Real) * x.1.val + x.2.1.val) /
      (((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Real) * M - J)) ?_
  refine Exists.intro (fun x =>
    (((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Real) * (x.1.val + M) +
      x.2.2.val) /
      (((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Real) * M - J)) ?_
  refine And.intro ?_ ?_
  . intro x
    rw [<- sub_div]
    have ha : (x.2.1.val : Real) <= J := by exact_mod_cast Nat.le_of_lt_succ x.2.1.isLt
    have hb : (x.2.2.val : Real) <= J := by exact_mod_cast Nat.le_of_lt_succ x.2.2.isLt
    have ha0 : (0 : Real) <= x.2.1.val := Nat.cast_nonneg _
    have hb0 : (0 : Real) <= x.2.2.val := Nat.cast_nonneg _
    refine And.intro ?_ ?_
    . rw [one_le_div hs]
      linarith
    . have h5 : 0 <= (((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Real) * M -
          ((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Real)) * (t - 1) :=
        mul_nonneg (by linarith) ht1.le
      have key : ((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Real) *
            (x.1.val + M) + x.2.2.val -
          (((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Real) * x.1.val +
            x.2.1.val) <=
          t * (((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Real) * M - J) := by
        nlinarith
      have e2 : t = t * (((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Real) * M -
          J) / (((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Real) * M - J) := by
        field_simp
      exact le_trans ((div_le_div_iff_of_pos_right hs).2 key) (le_of_eq e2.symm)
  . intro x y
    rw [div_lt_div_iff_of_pos_right hs]
    have hcast : (((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Real) *
          (x.1.val + M) + x.2.2.val <
        ((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Real) * y.1.val + y.2.1.val) <->
        (((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Int) *
          ((x.1.val : Int) + (M : Int)) + (x.2.2.val : Int) <
        ((J + 1 + Nat.ceil ((J : Real) * (1 + t) / (t - 1)) : Nat) : Int) * (y.1.val : Int) +
          (y.2.1.val : Int)) := by
      constructor
      . intro h
        exact_mod_cast h
      . intro h
        exact_mod_cast h
    rw [hcast, Q_key _ _ (J : Int) _ _ _ _ (by push_cast; omega) (by positivity)
      (by exact_mod_cast Nat.le_of_lt_succ y.2.1.isLt) (by positivity)
      (by exact_mod_cast Nat.le_of_lt_succ x.2.2.isLt)]
    simp only [Qlt, gt_iff_lt, Nat.cast_lt]

/-- Proposition 4.6, first half: Q(W, M, J) is an interval order (M >= 1). -/
theorem Q_interval (W M J : Nat) (hM : 1 <= M) : IsIntervalOrder (Qlt W M J) := by
  cases prop_Q W M J hM 2 (by norm_num) with
  | intro l hr =>
  cases hr with
  | intro r hlr =>
  exact Exists.intro l (Exists.intro r (And.intro (fun x => by linarith [(hlr.1 x).1]) hlr.2))

/-! ### Proposition 4.6 (prop:Q), second half

Every interval order that lies in C(t) for every t > 1 is isomorphic to an induced subposet of
some Q(W, M, J), and M = 1 suffices. The paper obtains a rational solution of a system of weak
inequalities by linear programming. Here one representation with lengths in [1, 1 + 1/N],
N = |X| + 1, is enough: after division by 1 + 1/N and a shift by a suitable multiple of 1/N,
the integer parts of the left endpoints are the levels sigma (`levels`). The coordinates alpha
and beta count right endpoints, with ties broken by an enumeration of X (`endpoint_ranks`); no
distinguishing representation is used. -/

/-- Two different multiples k/N, k'/N with k, k' < N cannot both bring `a` within 1/(N+1) above
an integer. -/
theorem shift_unique_aux (N : Nat) (a : Real) (k k' : Nat) (hkk : k < k') (hk' : k' < N)
    (h1 : Int.fract (a - (k : Real) / N) < 1 / ((N : Real) + 1))
    (h2 : Int.fract (a - (k' : Real) / N) < 1 / ((N : Real) + 1)) : False := by
  have hN : (0 : Real) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have he : 1 / ((N : Real) + 1) <= 1 / (N : Real) :=
    one_div_le_one_div_of_le hN (by linarith)
  have hep : (0 : Real) < 1 / (N : Real) := by positivity
  have hmul : (1 / (N : Real)) * N = 1 := by field_simp
  have hx : (k : Real) / N = k * (1 / (N : Real)) := by ring
  have hx' : (k' : Real) / N = k' * (1 / (N : Real)) := by ring
  have hk1 : (k : Real) + 1 <= k' := by exact_mod_cast hkk
  have hk2 : (k' : Real) + 1 <= N := by exact_mod_cast hk'
  have hk0 : (0 : Real) <= k := by positivity
  -- d = k'/N - k/N lies in [1/N, 1 - 1/N]
  have hd1 : 1 / (N : Real) <= (k' : Real) / N - (k : Real) / N := by
    rw [hx, hx']
    nlinarith [mul_nonneg (sub_nonneg.2 hk1) hep.le]
  have hd2 : (k' : Real) / N - (k : Real) / N <= 1 - 1 / (N : Real) := by
    rw [hx, hx']
    nlinarith [mul_nonneg (sub_nonneg.2 hk2) hep.le, mul_nonneg hk0 hep.le]
  have f1 := Int.fract_nonneg (a - (k : Real) / N)
  have f2 := Int.fract_nonneg (a - (k' : Real) / N)
  have e1 := Int.floor_add_fract (a - (k : Real) / N)
  have e2 := Int.floor_add_fract (a - (k' : Real) / N)
  rcases le_or_gt (Int.floor (a - (k : Real) / N)) (Int.floor (a - (k' : Real) / N)) with hm | hm
  . have hm' : ((Int.floor (a - (k : Real) / N) : Int) : Real) <= (Int.floor (a - (k' : Real) / N) : Int) := by
      exact_mod_cast hm
    linarith
  . have hm1 : Int.floor (a - (k' : Real) / N) + 1 <= Int.floor (a - (k : Real) / N) := hm
    have hm' : ((Int.floor (a - (k' : Real) / N) : Int) : Real) + 1 <= (Int.floor (a - (k : Real) / N) : Int) := by
      exact_mod_cast hm1
    linarith

/-- With more candidates than elements, some shift k/N keeps every `a x` at least 1/(N+1) above
the integer below it. -/
theorem exists_good_shift (a : X -> Real) (N : Nat) (hN : Fintype.card X < N) :
    exists k : Fin N, forall x, 1 / ((N : Real) + 1) <= Int.fract (a x - (k.val : Real) / N) := by
  by_contra hcon
  have hall : forall k : Fin N, exists x, Int.fract (a x - (k.val : Real) / N) < 1 / ((N : Real) + 1) := by
    intro k
    by_contra hk
    apply hcon
    refine Exists.intro k (fun x => ?_)
    by_contra hx
    exact hk (Exists.intro x (lt_of_not_ge hx))
  choose g hg using hall
  have hinj : Function.Injective g := by
    intro k k' hkk
    by_contra hne
    have h1 := hg k
    have h2 := hg k'
    rw [hkk] at h1
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : Ne k.val k'.val) with h | h
    . exact shift_unique_aux N (a (g k')) k.val k'.val h k'.isLt h1 h2
    . exact shift_unique_aux N (a (g k')) k'.val k.val h k.isLt h2 h1
  have hcard := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_fin] at hcard
  omega

/-- Integer levels: comparable elements are at least one level apart, and an element that is not
below another is at most one level below it. -/
theorem levels (lt : X -> X -> Prop) (h : forall t : Real, 1 < t -> InC lt t) :
    exists L : X -> Int, (forall x y, lt x y -> L x + 1 <= L y) /\
      (forall x y, Not (lt x y) -> L y <= L x + 1) := by
  have hc : (0 : Real) < ((Fintype.card X + 1 : Nat) : Real) := by positivity
  generalize hNdef : Fintype.card X + 1 = N at hc
  have hNX : Fintype.card X < N := by omega
  have ht : (1 : Real) < 1 + 1 / (N : Real) := by
    have : (0 : Real) < 1 / (N : Real) := by positivity
    linarith
  cases h (1 + 1 / (N : Real)) ht with
  | intro l hr =>
  cases hr with
  | intro r hlr =>
  have hs : (0 : Real) < (N : Real) / ((N : Real) + 1) := by positivity
  have hs1 : (N : Real) / ((N : Real) + 1) = 1 - 1 / ((N : Real) + 1) := by field_simp; ring
  have hs2 : (1 + 1 / (N : Real)) * ((N : Real) / ((N : Real) + 1)) = 1 := by field_simp
  cases exists_good_shift (fun x => l x * ((N : Real) / ((N : Real) + 1))) N hNX with
  | intro k hk =>
  refine Exists.intro
    (fun x => Int.floor (l x * ((N : Real) / ((N : Real) + 1)) - (k.val : Real) / N)) ?_
  refine And.intro ?_ ?_
  . intro x y hxy
    have h1 : r x < l y := (hlr.2 x y).1 hxy
    have h2 := (hlr.1 x).1
    have h3 : (l x + 1) * ((N : Real) / ((N : Real) + 1)) < l y * ((N : Real) / ((N : Real) + 1)) :=
      mul_lt_mul_of_pos_right (by linarith) hs
    have h4 := hk x
    have h5 := Int.floor_add_fract (l x * ((N : Real) / ((N : Real) + 1)) - (k.val : Real) / N)
    show Int.floor (l x * ((N : Real) / ((N : Real) + 1)) - (k.val : Real) / N) + 1 <=
      Int.floor (l y * ((N : Real) / ((N : Real) + 1)) - (k.val : Real) / N)
    apply Int.le_floor.2
    push_cast
    nlinarith
  . intro x y hxy
    have h1 : l y <= r x := by
      by_contra hc2
      exact hxy ((hlr.2 x y).2 (lt_of_not_ge hc2))
    have h2 := (hlr.1 x).2
    have h3 : (l y - l x) * ((N : Real) / ((N : Real) + 1)) <=
        (1 + 1 / (N : Real)) * ((N : Real) / ((N : Real) + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) hs.le
    have h5 := Int.lt_floor_add_one (l x * ((N : Real) / ((N : Real) + 1)) - (k.val : Real) / N)
    have h6 : Int.floor (l y * ((N : Real) / ((N : Real) + 1)) - (k.val : Real) / N) <
        Int.floor (l x * ((N : Real) / ((N : Real) + 1)) - (k.val : Real) / N) + 2 := by
      apply Int.floor_lt.2
      push_cast
      nlinarith
    show Int.floor (l y * ((N : Real) / ((N : Real) + 1)) - (k.val : Real) / N) <=
      Int.floor (l x * ((N : Real) / ((N : Real) + 1)) - (k.val : Real) / N) + 1
    omega

/-- Integer coordinates for the endpoints: `x < y` iff `be x < al y`, with `al` injective. -/
theorem endpoint_ranks (lt : X -> X -> Prop) (l r : X -> Real)
    (hlr : forall x y, lt x y <-> r x < l y) :
    exists (J : Nat) (al be : X -> Nat), (forall x, al x <= J /\ be x <= J) /\
      Function.Injective al /\ (forall x y, lt x y <-> be x < al y) := by
  classical
  let n := Fintype.card X
  let e : Equiv X (Fin n) := Fintype.equivFin X
  let A : X -> Nat := fun x => (Finset.univ.filter (fun z => r z < l x)).card
  let B : X -> Nat := fun x => (Finset.univ.filter (fun z => r z < r x)).card
  have hA : forall x, A x <= n := fun x => Finset.card_le_univ _
  have hB : forall x, B x <= n := fun x => Finset.card_le_univ _
  have he : forall x, (e x).val < n := fun x => (e x).isLt
  have key1 : forall x y, r x < l y -> B x < A y := by
    intro x y hxy
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    . refine Exists.intro x (And.intro ?_ ?_)
      . simpa using hxy
      . simp
    . intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_trans hz hxy
  have key2 : forall x y, Not (r x < l y) -> A y <= B x := by
    intro x y hxy
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_of_lt_of_le hz (le_of_not_gt hxy)
  refine Exists.intro (n * (n + 1) + n) (Exists.intro (fun x => A x * (n + 1) + (e x).val)
    (Exists.intro (fun x => B x * (n + 1) + n) ?_))
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro x
    have h1 := Nat.mul_le_mul_right (n + 1) (hA x)
    have h2 := Nat.mul_le_mul_right (n + 1) (hB x)
    have h3 := he x
    exact And.intro (by show A x * (n + 1) + (e x).val <= n * (n + 1) + n; omega)
      (by show B x * (n + 1) + n <= n * (n + 1) + n; omega)
  . intro x y hxy
    have hxy' : A x * (n + 1) + (e x).val = A y * (n + 1) + (e y).val := hxy
    have h1 : (A x * (n + 1) + (e x).val) % (n + 1) = (e x).val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (by have := he x; omega)
    have h2 : (A y * (n + 1) + (e y).val) % (n + 1) = (e y).val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (by have := he y; omega)
    rw [hxy', h2] at h1
    exact e.injective (Fin.ext h1.symm)
  . intro x y
    show lt x y <-> B x * (n + 1) + n < A y * (n + 1) + (e y).val
    rw [hlr x y]
    refine Iff.intro ?_ ?_
    . intro hxy
      have h1 := key1 x y hxy
      have h2 : (B x + 1) * (n + 1) <= A y * (n + 1) := Nat.mul_le_mul_right (n + 1) h1
      have h3 : (B x + 1) * (n + 1) = B x * (n + 1) + (n + 1) := by ring
      omega
    . intro hxy
      by_contra hc
      have h1 := key2 x y hc
      have h2 : A y * (n + 1) <= B x * (n + 1) := Nat.mul_le_mul_right (n + 1) h1
      have h3 := he y
      omega

/-- Proposition 4.6, second half, with M = 1: an order that lies in C(t) for every t > 1 is
isomorphic to an induced subposet of some Q(W, 1, J). -/
theorem prop_Q_converse (lt : X -> X -> Prop) (h : forall t : Real, 1 < t -> InC lt t) :
    exists (W J : Nat) (f : X -> QT W J), Function.Injective f /\
      (forall x y, lt x y <-> Qlt W 1 J (f x) (f y)) := by
  cases levels lt h with
  | intro L hL =>
  cases h 2 (by norm_num) with
  | intro l hr =>
  cases hr with
  | intro r hlr =>
  cases endpoint_ranks lt l r hlr.2 with
  | intro J hJ =>
  cases hJ with
  | intro al hJ =>
  cases hJ with
  | intro be hab =>
  cases (Set.finite_range L).bddBelow with
  | intro m hm =>
  cases (Set.finite_range L).bddAbove with
  | intro b hb =>
  have hm' : forall x, m <= L x := fun x => hm (Set.mem_range_self x)
  have hb' : forall x, L x <= b := fun x => hb (Set.mem_range_self x)
  refine Exists.intro ((b - m).toNat + 1) (Exists.intro J (Exists.intro
    (fun x => (Fin.mk (L x - m).toNat (by have := hm' x; have := hb' x; omega),
      (Fin.mk (al x) (Nat.lt_succ_of_le (hab.1 x).1), Fin.mk (be x) (Nat.lt_succ_of_le (hab.1 x).2)))) ?_))
  refine And.intro ?_ ?_
  . intro x y hxy
    have h1 : al x = al y := congrArg (fun q : QT ((b - m).toNat + 1) J => q.2.1.val) hxy
    exact hab.2.1 h1
  . intro x y
    have hx : (((L x - m).toNat : Nat) : Int) = L x - m := Int.toNat_of_nonneg (by have := hm' x; omega)
    have hy : (((L y - m).toNat : Nat) : Int) = L y - m := Int.toNat_of_nonneg (by have := hm' y; omega)
    show lt x y <-> ((((L y - m).toNat : Nat) : Int) - ((L x - m).toNat : Nat) > ((1 : Nat) : Int)) \/
      ((((L y - m).toNat : Nat) : Int) - ((L x - m).toNat : Nat) = ((1 : Nat) : Int) /\ al y > be x)
    rw [hx, hy]
    refine Iff.intro ?_ ?_
    . intro hxy
      have h1 := hL.1 x y hxy
      have h2 := (hab.2.2 x y).1 hxy
      rcases lt_or_eq_of_le h1 with h3 | h3
      . exact Or.inl (by push_cast; omega)
      . exact Or.inr (And.intro (by push_cast; omega) h2)
    . intro hq
      rcases hq with h1 | h1
      . by_contra hn
        have h2 := hL.2 x y hn
        push_cast at h1
        omega
      . exact (hab.2.2 x y).2 h1.2

/-- Proposition 4.6, second half, in the form of the paper: some Q(W, M, J) with M >= 1. -/
theorem prop_Q_converse' (lt : X -> X -> Prop) (h : forall t : Real, 1 < t -> InC lt t) :
    exists (W M J : Nat) (f : X -> QT W J), 1 <= M /\ Function.Injective f /\
      (forall x y, lt x y <-> Qlt W M J (f x) (f y)) := by
  cases prop_Q_converse lt h with
  | intro W hW =>
  cases hW with
  | intro J hJ =>
  cases hJ with
  | intro f hf =>
  exact Exists.intro W (Exists.intro 1 (Exists.intro J (Exists.intro f (And.intro le_rfl hf))))

/-! ### Theorem B: counts and arithmetic -/

/-- The grids of Theorem B and Proposition 4.1 named in the text: G(249, {24, 26}) has 450
elements and G(39, {3, 5}) has 72. -/
theorem grid_sizes : Fintype.card (Grid 249 24 26) = 450 /\ Fintype.card (Grid 39 3 5) = 72 := by
  decide +kernel

/-- Theorem B: t_0 = 1034103/10^6 < 26/25, and the window 249 = 10 * 24 + 9. -/
theorem theoremB_arith : ((1034103 : Real) / 1000000 < 26 / 25) /\ 10 * 24 + 9 = 249 := by
  norm_num

/-- After Theorem B: by Lemma 4.4, G(249, {24, 26}) lies in C(t) for every t > 26/25. -/
theorem slot_249 (t : Real) (ht : 26 / 25 < t) : InC (gridLt 249 24 26) t := by
  apply lem_slot 249 24 26 (by norm_num) t
  have e : ((26 : Nat) : Real) / (((24 : Nat) : Real) + 1) = 26 / 25 := by norm_num
  rw [e]
  exact ht

end HA05R

#print axioms HA05R.grid_interval_inj
#print axioms HA05R.lem_slot
#print axioms HA05R.lem_coarse
#print axioms HA05R.coarse_grid
#print axioms HA05R.Q_key
#print axioms HA05R.prop_Q
#print axioms HA05R.Q_interval
#print axioms HA05R.levels
#print axioms HA05R.endpoint_ranks
#print axioms HA05R.prop_Q_converse
#print axioms HA05R.prop_Q_converse'
#print axioms HA05R.grid_sizes
#print axioms HA05R.theoremB_arith
#print axioms HA05R.slot_249
