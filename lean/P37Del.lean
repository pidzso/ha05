/-
P37Del.lean: the one-point deletions of the order P37 of Theorem A of "Interval orders with interval lengths between 1 and t: four-dimensional examples and dimension bounds".

P37 is defined as in P37.lean: element i of Table 1 (i = 1, ..., 37) is `x : Fin 37` with
`x.val = i - 1`, it is the interval [alpha_i / 3, beta_i / 3], and x < y iff beta_x < alpha_y.
P37 - x is the order induced on the other 36 elements (`ltDel x`).

What is formalized:
* `P37_delete_dim3`: for every element x, P37 - x has a realizer of size 3 (three linear
  extensions whose intersection is P37 - x) and no realizer of size k for any k <= 2, so
  dim (P37 - x) = 3.
The realizers of size 3 are data found by the colouring test (the paper does not print them) and
are checked here by evaluation in the kernel (`del0`, ..., `del36`). The lower bound uses two
closed walks of 7 incomparable pairs, each pair forming an alternating cycle of length 2 with the
next; the walks use disjoint sets of elements, so one of them survives the deletion of any x, and
an odd closed walk of such pairs rules out a realizer of size 2. (The paper derives the lower
bound from dim P37 = 4 and Hiraguchi's theorem; this file does not use either.)
-/
import Mathlib

set_option Elab.async false

namespace HA05Del

/-! ### Linear extensions, realizers and dimension (as in P37.lean) -/

/-- `L` is a linear extension of the strict order `lt`: a strict total order containing `lt`. -/
def IsLinExt {X : Type*} (lt L : X -> X -> Prop) : Prop :=
  (forall x, Not (L x x)) /\ (forall x y z, L x y -> L y z -> L x z) /\
    (forall x y, Ne x y -> L x y \/ L y x) /\ (forall x y, lt x y -> L x y)

/-- A realizer of size `k`: `k` linear extensions whose intersection is exactly `lt`. -/
def IsRealizer {X : Type*} {k : Nat} (lt : X -> X -> Prop) (L : Fin k -> X -> X -> Prop) : Prop :=
  (forall i, IsLinExt lt (L i)) /\ (forall x y, lt x y <-> forall i, L i x y)

/-- `dim <= k`: there is a realizer of size `k` (the dimension is the least such `k`). -/
def DimLE {X : Type*} (lt : X -> X -> Prop) (k : Nat) : Prop :=
  exists L : Fin k -> X -> X -> Prop, IsRealizer lt L

/-! ### P37 -/

def alphaL : List Nat :=
  [0, 0, 1, 4, 5, 6, 6, 7, 7, 8, 8, 9, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 16, 16, 17, 17, 18,
    18, 19, 19, 20, 20, 21, 23, 24, 26, 27]

def betaL : List Nat :=
  [3, 6, 4, 7, 11, 9, 12, 10, 13, 11, 14, 12, 13, 14, 17, 15, 18, 16, 19, 17, 20, 18, 19, 22, 20,
    23, 21, 24, 22, 25, 23, 26, 24, 26, 27, 29, 30]

/-- The order of P37 on indices 0, ..., 36. -/
def ltN (y z : Nat) : Prop := betaL.getD y 0 < alphaL.getD z 0

instance (y z : Nat) : Decidable (ltN y z) := inferInstanceAs (Decidable (_ < _))

/-- The order of P37: x < y iff beta_x < alpha_y. -/
def lt37 (x y : Fin 37) : Prop := ltN x.val y.val

instance : DecidableRel lt37 := fun x y => inferInstanceAs (Decidable (ltN x.val y.val))

def le37 (x y : Fin 37) : Prop := x = y \/ lt37 x y

instance (x y : Fin 37) : Decidable (le37 x y) := by unfold le37; infer_instance

/-- The order of P37 - x on the elements other than `x`. -/
def ltDel (x : Fin 37) (y z : {y : Fin 37 // Ne y x}) : Prop := lt37 y.1 z.1

/-! ### The lower bound: no realizer of size 2 -/

/-- In a realizer, every incomparable pair is reversed by some member. -/
theorem reversed_of_realizer {X : Type*} {k : Nat} {lt : X -> X -> Prop}
    {L : Fin k -> X -> X -> Prop} (hL : IsRealizer lt L) (a b : X) (hab : Ne a b)
    (hn : Not (lt a b)) : exists i, L i b a := by
  by_contra hne
  apply hn
  apply (hL.2 a b).2
  intro i
  rcases (hL.1 i).2.2.1 a b hab with h | h
  . exact h
  . exact absurd (Exists.intro i h) hne

/-- Two pairs `(a, b)`, `(a', b')` with `a <= b'` and `a' <= b` (an alternating cycle of length 2)
are not both reversed by one linear extension. -/
theorem no_common_reverser {X : Type*} {lt L : X -> X -> Prop} (hL : IsLinExt lt L)
    (a b a' b' : X) (r1 : L b a) (r2 : L b' a') (h1 : a = b' \/ lt a b')
    (h2 : a' = b \/ lt a' b) : False := by
  have s1 : L b b' := by
    rcases h1 with h | h
    . rw [<- h]; exact r1
    . exact hL.2.1 _ _ _ r1 (hL.2.2.2 _ _ h)
  have s2 : L b a' := hL.2.1 _ _ _ s1 r2
  have s3 : L b b := by
    rcases h2 with h | h
    . rw [h] at s2; exact s2
    . exact hL.2.1 _ _ _ s2 (hL.2.2.2 _ _ h)
  exact hL.1 b s3

/-- A closed walk of 7 pairs of distinct elements `(a_i, b_i)` with `a_i` not below `b_i`, each
forming an alternating cycle of length 2 with the next, rules out every realizer of size at most 2. -/
theorem no_small_realizer_of_odd7 {X : Type*} {lt : X -> X -> Prop} {k : Nat} (hk : k <= 2)
    (C : Fin 7 -> Prod X X) (hinc : forall i, Ne (C i).1 (C i).2 /\ Not (lt (C i).1 (C i).2))
    (hadj : forall i : Fin 7, ((C i).1 = (C (i + 1)).2 \/ lt (C i).1 (C (i + 1)).2) /\
      ((C (i + 1)).1 = (C i).2 \/ lt (C (i + 1)).1 (C i).2)) :
    Not (DimLE lt k) := by
  intro hD
  cases hD with
  | intro L hL =>
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      . subst h
        exact absurd ((hL.2 _ _).2 (fun i => i.elim0)) (hinc 0).2
      . exact h
    have : Nonempty (Fin k) := Nonempty.intro (Fin.mk 0 hk0)
    let col : Fin 7 -> Fin 2 := fun i =>
      Fin.castLE hk (Classical.epsilon (fun j => L j (C i).2 (C i).1))
    have hcol : forall i : Fin 7, Ne (col i) (col (i + 1)) := by
      intro i heq
      have r1 : L (Classical.epsilon (fun j => L j (C i).2 (C i).1)) (C i).2 (C i).1 :=
        Classical.epsilon_spec (reversed_of_realizer hL _ _ (hinc i).1 (hinc i).2)
      have r2 : L (Classical.epsilon (fun j => L j (C (i + 1)).2 (C (i + 1)).1))
          (C (i + 1)).2 (C (i + 1)).1 :=
        Classical.epsilon_spec (reversed_of_realizer hL _ _ (hinc (i + 1)).1 (hinc (i + 1)).2)
      have hij := Fin.castLE_injective hk heq
      rw [<- hij] at r2
      exact no_common_reverser (hL.1 _) _ _ _ _ r1 r2 (hadj i).1 (hadj i).2
    -- an odd cycle has no proper 2-colouring
    have h0 : Not ((col 0).val = (col 1).val) := fun h => hcol 0 (Fin.ext h)
    have h1 : Not ((col 1).val = (col 2).val) := fun h => hcol 1 (Fin.ext h)
    have h2 : Not ((col 2).val = (col 3).val) := fun h => hcol 2 (Fin.ext h)
    have h3 : Not ((col 3).val = (col 4).val) := fun h => hcol 3 (Fin.ext h)
    have h4 : Not ((col 4).val = (col 5).val) := fun h => hcol 4 (Fin.ext h)
    have h5 : Not ((col 5).val = (col 6).val) := fun h => hcol 5 (Fin.ext h)
    have h6 : Not ((col 6).val = (col 0).val) := fun h => hcol 6 (Fin.ext h)
    have b0 := (col 0).isLt
    have b1 := (col 1).isLt
    have b2 := (col 2).isLt
    have b3 := (col 3).isLt
    have b4 := (col 4).isLt
    have b5 := (col 5).isLt
    have b6 := (col 6).isLt
    omega

/-- Two closed walks of 7 incomparable pairs of P37, in the labels of Table 1: (1,2), (2,4),
(4,8), (3,4), (4,5), (5,10), (2,5) and (6,7), (7,13), (13,18), (18,20), (20,25), (14,20),
(7,14). -/
def C1 : Fin 7 -> Prod (Fin 37) (Fin 37) := ![(0, 1), (1, 3), (3, 7), (2, 3), (3, 4), (4, 9), (1, 4)]
def C2 : Fin 7 -> Prod (Fin 37) (Fin 37) :=
  ![(5, 6), (6, 12), (12, 17), (17, 19), (19, 24), (13, 19), (6, 13)]

/-- A closed walk of 7 incomparable pairs, consecutive pairs forming alternating cycles of length 2. -/
def OddWalk (C : Fin 7 -> Prod (Fin 37) (Fin 37)) : Prop :=
  (forall i, Ne (C i).1 (C i).2 /\ Not (lt37 (C i).1 (C i).2) /\ Not (lt37 (C i).2 (C i).1)) /\
    (forall i, le37 (C i).1 (C (i + 1)).2 /\ le37 (C (i + 1)).1 (C i).2)

instance (C : Fin 7 -> Prod (Fin 37) (Fin 37)) : Decidable (OddWalk C) := by
  unfold OddWalk; infer_instance

theorem C1_C2_odd : OddWalk C1 /\ OddWalk C2 := by
  refine And.intro ?_ ?_ <;> decide +kernel

/-- The two walks use disjoint sets of elements, so every x is avoided by one of them. -/
theorem C1_C2_cover : forall x : Fin 37,
    (forall i, Ne (C1 i).1 x /\ Ne (C1 i).2 x) \/ (forall i, Ne (C2 i).1 x /\ Ne (C2 i).2 x) := by
  decide +kernel

theorem del_no_small_realizer (x : Fin 37) (C : Fin 7 -> Prod (Fin 37) (Fin 37))
    (hC : OddWalk C) (hx : forall i, Ne (C i).1 x /\ Ne (C i).2 x) (k : Nat) (hk : k <= 2) :
    Not (DimLE (ltDel x) k) := by
  let C' : Fin 7 -> Prod {y : Fin 37 // Ne y x} {y : Fin 37 // Ne y x} :=
    fun i => (Subtype.mk (C i).1 (hx i).1, Subtype.mk (C i).2 (hx i).2)
  apply no_small_realizer_of_odd7 hk C'
  . intro i
    refine And.intro ?_ ?_
    . intro h; exact (hC.1 i).1 (congrArg Subtype.val h)
    . exact (hC.1 i).2.1
  . intro i
    refine And.intro ?_ ?_
    . rcases (hC.2 i).1 with h | h
      . exact Or.inl (Subtype.ext h)
      . exact Or.inr h
    . rcases (hC.2 i).2 with h | h
      . exact Or.inl (Subtype.ext h)
      . exact Or.inr h

/-! ### The upper bound: realizers of size 3 -/

/-- Position of index `y` (label `y + 1`) in row `k` of a table `D` of three rows. -/
def dpos (D : List (List Nat)) (k y : Nat) : Nat := (D.getD k []).idxOf (y + 1)

/-- The three rows `D` give a realizer of P37 - x (x an index 0, ..., 36): each row lists every
label other than that of `x` exactly once; distinct indices other than `x` have distinct positions;
each row is a linear extension; and an index precedes another in all three rows only if it lies
below it in P37. -/
def DelOK (x : Nat) (D : List (List Nat)) : Prop :=
  (forall k, Membership.mem (List.range 3) k ->
    (D.getD k []).Perm ((List.range' 1 37).erase (x + 1))) /\
  (forall k, Membership.mem (List.range 3) k -> forall y, Membership.mem (List.range 37) y ->
    forall z, Membership.mem (List.range 37) z -> Not (y = x) -> Not (z = x) ->
    dpos D k y = dpos D k z -> y = z) /\
  (forall k, Membership.mem (List.range 3) k -> forall y, Membership.mem (List.range 37) y ->
    forall z, Membership.mem (List.range 37) z -> Not (y = x) -> Not (z = x) ->
    ltN y z -> dpos D k y < dpos D k z) /\
  (forall y, Membership.mem (List.range 37) y -> forall z, Membership.mem (List.range 37) z ->
    Not (y = x) -> Not (z = x) ->
    (forall k, Membership.mem (List.range 3) k -> dpos D k y < dpos D k z) -> ltN y z)

instance (x : Nat) (D : List (List Nat)) : Decidable (DelOK x D) := by
  unfold DelOK; infer_instance

/-- Three linear orders of P37 - x for x = element 1 of Table 1. -/
def D0 : List (List Nat) := [
  [4, 2, 3, 11, 8, 6, 14, 13, 9, 12, 7, 10, 5, 17, 22, 15, 20, 18, 16, 28, 30, 26, 29, 27, 24, 25, 21, 23, 19, 31, 35, 32, 33, 36, 34, 37],
  [3, 6, 2, 8, 4, 15, 5, 10, 17, 16, 7, 12, 19, 18, 9, 13, 20, 14, 11, 23, 22, 32, 31, 21, 25, 33, 24, 27, 29, 34, 26, 35, 30, 28, 37, 36],
  [3, 5, 7, 2, 9, 4, 10, 12, 6, 13, 8, 19, 21, 11, 14, 16, 24, 23, 18, 26, 25, 20, 15, 27, 28, 22, 17, 29, 34, 30, 33, 31, 36, 32, 37, 35]]

theorem del0 : DelOK 0 D0 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 2 of Table 1. -/
def D1 : List (List Nat) := [
  [3, 1, 9, 7, 5, 4, 12, 10, 6, 13, 8, 21, 16, 14, 11, 24, 23, 18, 26, 25, 20, 15, 28, 27, 22, 17, 29, 30, 19, 31, 35, 33, 36, 34, 32, 37],
  [1, 3, 8, 6, 4, 15, 10, 5, 17, 16, 12, 7, 19, 18, 13, 9, 20, 11, 14, 22, 26, 23, 32, 31, 25, 21, 33, 27, 29, 24, 34, 35, 30, 28, 37, 36],
  [1, 4, 3, 11, 6, 8, 14, 13, 7, 10, 12, 5, 19, 17, 9, 22, 15, 20, 18, 16, 28, 30, 29, 27, 25, 23, 32, 24, 21, 34, 33, 31, 26, 36, 37, 35]]

theorem del1 : DelOK 1 D1 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 3 of Table 1. -/
def D2 : List (List Nat) := [
  [2, 1, 9, 4, 11, 6, 13, 8, 14, 12, 10, 5, 16, 7, 24, 23, 18, 26, 25, 20, 15, 28, 27, 22, 17, 29, 21, 19, 31, 35, 33, 30, 36, 34, 32, 37],
  [1, 7, 5, 4, 2, 10, 12, 8, 6, 19, 13, 9, 21, 20, 14, 11, 22, 18, 16, 26, 24, 17, 15, 29, 27, 25, 23, 32, 34, 30, 33, 31, 35, 28, 37, 36],
  [1, 6, 2, 8, 4, 15, 5, 10, 17, 7, 16, 12, 18, 11, 14, 9, 13, 22, 20, 28, 30, 19, 23, 31, 32, 21, 25, 33, 27, 29, 24, 34, 26, 36, 37, 35]]

theorem del2 : DelOK 2 D2 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 4 of Table 1. -/
def D3 : List (List Nat) := [
  [2, 3, 1, 11, 9, 6, 13, 8, 14, 12, 10, 5, 16, 7, 24, 23, 18, 26, 25, 20, 15, 28, 27, 22, 17, 29, 21, 19, 31, 35, 33, 30, 36, 34, 32, 37],
  [1, 3, 7, 5, 2, 10, 12, 8, 6, 19, 13, 9, 21, 20, 14, 11, 22, 18, 16, 26, 24, 17, 15, 29, 27, 25, 23, 32, 34, 30, 33, 31, 35, 28, 37, 36],
  [1, 3, 6, 2, 8, 15, 5, 10, 17, 7, 16, 12, 18, 11, 14, 9, 13, 22, 20, 28, 30, 19, 23, 31, 32, 21, 25, 33, 27, 29, 24, 34, 26, 36, 37, 35]]

theorem del3 : DelOK 3 D3 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 5 of Table 1. -/
def D4 : List (List Nat) := [
  [2, 3, 1, 8, 6, 4, 15, 10, 17, 12, 7, 19, 18, 13, 9, 21, 20, 14, 11, 22, 16, 23, 32, 30, 31, 28, 25, 33, 29, 27, 24, 34, 26, 37, 36, 35],
  [1, 4, 3, 6, 2, 13, 8, 14, 10, 16, 11, 9, 12, 7, 21, 24, 23, 22, 20, 18, 26, 19, 17, 15, 27, 29, 25, 34, 33, 31, 35, 28, 30, 36, 32, 37],
  [1, 3, 7, 2, 9, 4, 11, 12, 10, 6, 8, 18, 16, 14, 13, 25, 26, 20, 24, 15, 27, 28, 22, 17, 29, 30, 23, 19, 31, 32, 21, 35, 33, 36, 34, 37]]

theorem del4 : DelOK 4 D4 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 6 of Table 1. -/
def D5 : List (List Nat) := [
  [2, 3, 1, 9, 4, 13, 12, 7, 10, 5, 8, 21, 20, 15, 18, 16, 14, 11, 26, 28, 27, 24, 25, 23, 19, 22, 17, 33, 31, 29, 35, 30, 36, 34, 32, 37],
  [1, 3, 7, 5, 2, 8, 4, 10, 12, 19, 17, 11, 14, 13, 9, 22, 16, 23, 24, 18, 25, 26, 15, 20, 32, 29, 27, 21, 34, 30, 31, 35, 33, 28, 37, 36],
  [1, 4, 2, 3, 11, 8, 15, 14, 5, 10, 17, 16, 7, 12, 18, 9, 13, 22, 20, 28, 30, 29, 19, 23, 31, 32, 21, 25, 33, 24, 27, 34, 26, 36, 37, 35]]

theorem del5 : DelOK 5 D5 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 7 of Table 1. -/
def D6 : List (List Nat) := [
  [2, 3, 1, 9, 4, 6, 13, 8, 15, 14, 5, 10, 16, 12, 21, 18, 11, 25, 19, 23, 22, 17, 20, 32, 33, 28, 30, 31, 27, 29, 24, 34, 26, 37, 36, 35],
  [1, 3, 5, 6, 2, 8, 4, 10, 17, 12, 19, 13, 9, 20, 21, 11, 14, 22, 16, 23, 24, 18, 26, 25, 15, 29, 27, 34, 31, 33, 35, 30, 28, 36, 32, 37],
  [1, 4, 2, 3, 11, 12, 10, 5, 8, 6, 15, 18, 16, 14, 9, 13, 26, 24, 20, 27, 28, 17, 22, 29, 30, 23, 19, 32, 31, 25, 21, 35, 33, 36, 34, 37]]

theorem del6 : DelOK 6 D6 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 8 of Table 1. -/
def D7 : List (List Nat) := [
  [2, 1, 4, 3, 11, 6, 14, 13, 9, 10, 12, 7, 5, 19, 16, 24, 23, 18, 26, 25, 17, 20, 15, 27, 22, 32, 29, 21, 34, 33, 31, 35, 30, 28, 37, 36],
  [3, 1, 5, 7, 2, 9, 4, 12, 10, 6, 13, 21, 14, 11, 22, 20, 18, 16, 26, 15, 28, 27, 24, 17, 30, 29, 25, 23, 19, 31, 35, 33, 36, 34, 32, 37],
  [1, 3, 6, 4, 2, 15, 5, 10, 17, 16, 7, 12, 18, 19, 9, 13, 20, 11, 14, 28, 22, 30, 23, 32, 31, 25, 21, 33, 29, 24, 27, 34, 26, 36, 37, 35]]

theorem del7 : DelOK 7 D7 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 9 of Table 1. -/
def D8 : List (List Nat) := [
  [2, 1, 4, 3, 11, 6, 13, 8, 14, 12, 7, 10, 5, 16, 24, 23, 18, 26, 25, 20, 15, 28, 27, 22, 17, 29, 21, 19, 33, 31, 35, 30, 36, 34, 32, 37],
  [3, 1, 5, 7, 4, 2, 10, 12, 8, 6, 19, 13, 21, 20, 14, 11, 22, 18, 16, 26, 24, 17, 15, 29, 27, 25, 23, 32, 34, 30, 31, 35, 33, 28, 37, 36],
  [1, 3, 6, 2, 8, 4, 15, 5, 10, 17, 16, 7, 12, 18, 11, 14, 13, 22, 20, 28, 30, 19, 23, 31, 32, 21, 25, 33, 27, 29, 24, 34, 26, 36, 37, 35]]

theorem del8 : DelOK 8 D8 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 10 of Table 1. -/
def D9 : List (List Nat) := [
  [2, 3, 1, 9, 4, 12, 6, 13, 5, 7, 8, 21, 14, 11, 22, 16, 24, 23, 18, 26, 25, 20, 15, 28, 27, 19, 17, 33, 31, 29, 35, 30, 36, 34, 32, 37],
  [1, 3, 7, 5, 6, 2, 8, 4, 12, 17, 19, 15, 18, 13, 9, 20, 16, 11, 14, 26, 27, 24, 25, 23, 22, 32, 29, 21, 34, 30, 31, 35, 33, 28, 37, 36],
  [1, 4, 2, 3, 11, 8, 6, 15, 14, 5, 17, 16, 7, 9, 13, 12, 20, 18, 28, 22, 30, 29, 19, 23, 31, 32, 21, 25, 33, 24, 27, 34, 26, 36, 37, 35]]

theorem del9 : DelOK 9 D9 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 11 of Table 1. -/
def D10 : List (List Nat) := [
  [2, 3, 1, 9, 6, 4, 13, 12, 7, 10, 5, 8, 21, 16, 14, 24, 23, 18, 26, 25, 20, 15, 28, 27, 22, 17, 29, 19, 31, 35, 33, 30, 36, 34, 32, 37],
  [1, 3, 7, 5, 2, 8, 4, 10, 12, 6, 19, 17, 18, 13, 9, 20, 14, 22, 15, 16, 26, 29, 27, 24, 25, 21, 23, 32, 34, 30, 33, 31, 35, 28, 37, 36],
  [1, 4, 3, 6, 2, 8, 15, 14, 5, 10, 17, 16, 7, 9, 12, 13, 22, 20, 18, 28, 30, 19, 23, 31, 32, 21, 25, 33, 27, 29, 24, 34, 26, 36, 37, 35]]

theorem del10 : DelOK 10 D10 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 12 of Table 1. -/
def D11 : List (List Nat) := [
  [2, 3, 1, 9, 4, 11, 6, 13, 8, 14, 10, 5, 16, 7, 21, 24, 23, 18, 26, 25, 19, 22, 17, 20, 15, 30, 31, 29, 27, 35, 33, 28, 36, 34, 32, 37],
  [1, 4, 2, 3, 10, 8, 6, 15, 5, 17, 7, 19, 9, 13, 20, 21, 14, 11, 22, 16, 18, 25, 23, 32, 33, 27, 29, 24, 34, 31, 26, 35, 28, 30, 37, 36],
  [1, 3, 7, 5, 6, 2, 8, 4, 15, 10, 18, 16, 11, 14, 13, 9, 20, 28, 27, 17, 22, 29, 30, 19, 26, 23, 31, 32, 24, 25, 21, 34, 33, 36, 37, 35]]

theorem del11 : DelOK 11 D11 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 13 of Table 1. -/
def D12 : List (List Nat) := [
  [2, 3, 1, 9, 8, 4, 12, 7, 10, 5, 6, 21, 20, 15, 18, 16, 14, 11, 26, 28, 27, 24, 25, 23, 19, 22, 17, 33, 31, 29, 35, 30, 36, 34, 32, 37],
  [1, 3, 7, 5, 6, 4, 2, 10, 12, 8, 19, 9, 17, 11, 14, 22, 16, 23, 24, 18, 25, 26, 15, 20, 32, 29, 27, 21, 34, 30, 31, 35, 33, 28, 37, 36],
  [1, 2, 4, 3, 11, 6, 8, 15, 14, 5, 10, 17, 16, 7, 12, 18, 9, 22, 20, 28, 30, 29, 19, 23, 31, 32, 21, 25, 33, 24, 27, 34, 26, 36, 37, 35]]

theorem del12 : DelOK 12 D12 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 14 of Table 1. -/
def D13 : List (List Nat) := [
  [2, 1, 4, 3, 11, 6, 13, 9, 10, 12, 5, 8, 16, 7, 24, 23, 18, 26, 25, 15, 20, 28, 27, 22, 17, 30, 29, 19, 31, 21, 35, 33, 36, 34, 32, 37],
  [3, 1, 6, 4, 2, 8, 15, 5, 10, 17, 7, 16, 12, 19, 18, 11, 13, 9, 22, 26, 20, 29, 27, 25, 23, 32, 24, 21, 34, 33, 31, 35, 30, 28, 37, 36],
  [1, 3, 7, 5, 2, 9, 8, 4, 12, 10, 6, 13, 21, 19, 20, 17, 11, 22, 15, 18, 16, 28, 30, 23, 31, 32, 25, 33, 24, 27, 29, 34, 26, 36, 37, 35]]

theorem del13 : DelOK 13 D13 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 15 of Table 1. -/
def D14 : List (List Nat) := [
  [2, 3, 1, 9, 4, 11, 6, 13, 8, 14, 10, 5, 16, 12, 7, 23, 18, 26, 24, 25, 20, 28, 27, 21, 22, 19, 17, 31, 29, 35, 34, 33, 30, 36, 32, 37],
  [1, 4, 2, 3, 12, 5, 10, 8, 6, 17, 7, 19, 9, 13, 21, 20, 11, 14, 22, 16, 24, 18, 27, 25, 23, 32, 33, 29, 34, 30, 31, 26, 35, 28, 37, 36],
  [1, 3, 7, 5, 6, 2, 8, 4, 10, 17, 12, 18, 16, 14, 11, 13, 9, 22, 20, 28, 30, 26, 29, 19, 23, 31, 32, 25, 21, 33, 27, 24, 36, 34, 37, 35]]

theorem del14 : DelOK 14 D14 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 16 of Table 1. -/
def D15 : List (List Nat) := [
  [2, 3, 1, 9, 4, 12, 10, 6, 13, 7, 8, 5, 21, 14, 11, 24, 23, 22, 18, 26, 25, 20, 15, 28, 27, 17, 19, 33, 31, 29, 35, 30, 36, 34, 32, 37],
  [1, 3, 5, 7, 6, 2, 8, 4, 10, 12, 19, 17, 18, 15, 13, 9, 20, 11, 14, 26, 27, 25, 22, 23, 32, 29, 24, 21, 34, 30, 31, 35, 33, 28, 37, 36],
  [1, 4, 2, 3, 11, 8, 6, 15, 14, 5, 13, 10, 17, 7, 9, 12, 20, 18, 28, 22, 30, 29, 19, 23, 31, 32, 21, 25, 33, 24, 27, 34, 26, 36, 37, 35]]

theorem del15 : DelOK 15 D15 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 17 of Table 1. -/
def D16 : List (List Nat) := [
  [2, 3, 1, 9, 8, 4, 12, 10, 6, 15, 7, 13, 5, 20, 21, 14, 11, 22, 16, 24, 23, 18, 30, 28, 26, 25, 19, 33, 31, 29, 27, 35, 36, 34, 32, 37],
  [1, 3, 5, 7, 6, 4, 2, 10, 12, 8, 19, 18, 16, 11, 14, 13, 9, 25, 26, 23, 24, 21, 22, 20, 15, 32, 27, 29, 34, 31, 35, 33, 28, 30, 37, 36],
  [1, 2, 4, 3, 11, 6, 13, 8, 14, 15, 9, 10, 5, 16, 7, 12, 18, 20, 27, 28, 22, 29, 30, 19, 23, 31, 32, 25, 21, 33, 24, 34, 26, 36, 37, 35]]

theorem del16 : DelOK 16 D16 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 18 of Table 1. -/
def D17 : List (List Nat) := [
  [2, 1, 4, 3, 9, 11, 12, 6, 13, 10, 5, 8, 16, 7, 14, 26, 24, 25, 23, 15, 20, 28, 27, 22, 17, 30, 29, 21, 19, 31, 35, 33, 36, 34, 32, 37],
  [3, 1, 7, 5, 2, 8, 9, 4, 12, 10, 6, 19, 13, 21, 17, 20, 14, 11, 22, 16, 24, 26, 15, 27, 29, 23, 25, 32, 34, 33, 31, 35, 30, 28, 37, 36],
  [1, 3, 6, 4, 2, 8, 15, 14, 5, 10, 16, 17, 11, 13, 7, 12, 19, 9, 22, 20, 28, 30, 23, 31, 32, 21, 25, 33, 29, 27, 24, 34, 26, 36, 37, 35]]

theorem del17 : DelOK 17 D17 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 19 of Table 1. -/
def D18 : List (List Nat) := [
  [2, 3, 1, 9, 8, 4, 12, 10, 6, 13, 5, 17, 7, 21, 14, 11, 22, 16, 24, 23, 18, 26, 25, 20, 15, 30, 33, 31, 29, 27, 35, 28, 36, 34, 32, 37],
  [1, 3, 7, 5, 6, 2, 4, 13, 10, 12, 8, 15, 9, 20, 18, 16, 11, 14, 28, 26, 27, 24, 25, 21, 23, 22, 17, 32, 29, 34, 31, 35, 33, 30, 37, 36],
  [1, 4, 2, 3, 11, 6, 8, 14, 15, 5, 10, 16, 17, 7, 12, 18, 9, 13, 20, 22, 29, 30, 23, 31, 32, 21, 25, 33, 27, 24, 34, 26, 28, 36, 37, 35]]

theorem del18 : DelOK 18 D18 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 20 of Table 1. -/
def D19 : List (List Nat) := [
  [2, 3, 1, 9, 4, 12, 10, 6, 13, 5, 7, 8, 21, 14, 11, 22, 16, 24, 23, 18, 26, 25, 15, 28, 27, 19, 17, 33, 31, 29, 35, 30, 36, 34, 32, 37],
  [1, 3, 7, 5, 6, 2, 8, 4, 10, 12, 17, 19, 15, 18, 16, 11, 13, 14, 9, 26, 27, 24, 25, 23, 22, 32, 29, 21, 34, 30, 31, 35, 33, 28, 37, 36],
  [1, 4, 2, 3, 11, 8, 6, 15, 14, 5, 13, 10, 17, 16, 7, 12, 18, 9, 28, 22, 30, 29, 19, 23, 31, 32, 21, 25, 33, 24, 27, 34, 26, 36, 37, 35]]

theorem del19 : DelOK 19 D19 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 21 of Table 1. -/
def D20 : List (List Nat) := [
  [2, 3, 1, 8, 6, 4, 15, 10, 5, 17, 16, 12, 7, 19, 18, 13, 9, 20, 14, 11, 28, 22, 30, 23, 32, 31, 25, 33, 29, 27, 24, 34, 26, 37, 36, 35],
  [1, 3, 7, 5, 2, 9, 4, 11, 12, 10, 6, 13, 8, 16, 14, 24, 23, 18, 26, 25, 20, 15, 27, 28, 22, 17, 29, 30, 19, 33, 31, 35, 36, 32, 34, 37],
  [1, 4, 3, 6, 2, 8, 11, 14, 9, 13, 7, 10, 12, 5, 19, 22, 20, 18, 16, 26, 24, 17, 15, 27, 29, 25, 23, 34, 31, 35, 32, 33, 30, 28, 36, 37]]

theorem del20 : DelOK 20 D20 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 22 of Table 1. -/
def D21 : List (List Nat) := [
  [2, 1, 4, 3, 11, 12, 6, 13, 8, 15, 14, 9, 10, 7, 5, 20, 18, 16, 26, 28, 17, 30, 29, 27, 24, 25, 23, 19, 32, 31, 21, 35, 33, 36, 34, 37],
  [3, 1, 7, 5, 2, 9, 8, 4, 10, 6, 14, 13, 12, 21, 19, 16, 11, 23, 24, 18, 25, 26, 20, 15, 27, 17, 29, 34, 33, 31, 35, 30, 28, 36, 32, 37],
  [1, 3, 5, 6, 4, 2, 10, 8, 17, 15, 16, 7, 12, 18, 19, 9, 13, 20, 21, 11, 14, 23, 31, 32, 25, 33, 24, 27, 29, 34, 28, 30, 26, 37, 36, 35]]

theorem del21 : DelOK 21 D21 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 23 of Table 1. -/
def D22 : List (List Nat) := [
  [2, 3, 1, 9, 8, 6, 4, 14, 11, 13, 12, 7, 10, 5, 21, 16, 24, 18, 26, 25, 20, 15, 28, 27, 22, 17, 29, 30, 19, 34, 33, 31, 36, 32, 37, 35],
  [1, 4, 3, 6, 2, 8, 15, 5, 10, 17, 16, 7, 12, 19, 18, 13, 9, 21, 20, 11, 14, 25, 22, 31, 33, 24, 27, 29, 34, 26, 35, 28, 32, 30, 37, 36],
  [1, 3, 7, 5, 2, 4, 11, 10, 12, 6, 13, 8, 19, 17, 14, 9, 22, 15, 20, 18, 16, 30, 32, 28, 29, 31, 26, 27, 24, 25, 21, 35, 33, 36, 34, 37]]

theorem del22 : DelOK 22 D22 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 24 of Table 1. -/
def D23 : List (List Nat) := [
  [2, 3, 1, 9, 4, 11, 12, 6, 13, 8, 15, 14, 7, 10, 5, 16, 18, 26, 25, 20, 28, 27, 17, 22, 30, 29, 23, 19, 31, 32, 21, 35, 33, 36, 34, 37],
  [1, 4, 3, 5, 2, 10, 8, 6, 17, 15, 16, 7, 14, 11, 13, 9, 12, 21, 23, 19, 22, 20, 18, 32, 28, 30, 31, 29, 27, 25, 34, 33, 26, 37, 36, 35],
  [1, 3, 7, 5, 6, 2, 8, 4, 10, 12, 19, 18, 9, 13, 20, 21, 11, 14, 22, 16, 25, 26, 23, 15, 17, 33, 27, 29, 34, 31, 35, 30, 28, 36, 32, 37]]

theorem del23 : DelOK 23 D23 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 25 of Table 1. -/
def D24 : List (List Nat) := [
  [2, 1, 4, 3, 11, 12, 10, 6, 13, 8, 14, 9, 5, 7, 20, 18, 16, 26, 24, 15, 28, 27, 22, 17, 30, 29, 23, 19, 31, 32, 21, 33, 36, 35, 34, 37],
  [3, 1, 6, 4, 2, 8, 15, 5, 10, 17, 16, 7, 12, 19, 18, 9, 13, 20, 21, 14, 11, 23, 22, 32, 33, 30, 31, 28, 29, 27, 24, 34, 26, 37, 35, 36],
  [1, 3, 7, 5, 2, 9, 8, 4, 6, 14, 13, 10, 12, 21, 11, 19, 22, 16, 23, 24, 17, 18, 15, 26, 20, 27, 29, 34, 31, 35, 30, 33, 28, 36, 32, 37]]

theorem del24 : DelOK 24 D24 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 26 of Table 1. -/
def D25 : List (List Nat) := [
  [2, 3, 1, 5, 8, 6, 4, 15, 10, 17, 16, 7, 12, 19, 18, 13, 9, 21, 20, 11, 14, 23, 22, 32, 30, 31, 28, 29, 25, 27, 33, 24, 36, 34, 37, 35],
  [1, 4, 3, 5, 6, 2, 8, 14, 11, 13, 9, 10, 12, 7, 21, 22, 19, 16, 24, 23, 17, 18, 25, 20, 15, 33, 27, 29, 34, 31, 35, 28, 30, 36, 32, 37],
  [1, 3, 7, 2, 9, 4, 11, 12, 10, 6, 13, 8, 14, 15, 5, 20, 18, 16, 27, 28, 24, 25, 22, 17, 29, 30, 23, 19, 31, 32, 21, 35, 34, 33, 37, 36]]

theorem del25 : DelOK 25 D25 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 27 of Table 1. -/
def D26 : List (List Nat) := [
  [2, 3, 1, 9, 4, 12, 10, 6, 13, 5, 7, 8, 21, 20, 14, 11, 22, 16, 24, 23, 18, 26, 25, 15, 28, 17, 30, 19, 33, 31, 29, 35, 36, 34, 32, 37],
  [1, 3, 7, 5, 6, 2, 8, 4, 10, 12, 19, 17, 18, 15, 16, 11, 13, 14, 9, 25, 26, 23, 24, 21, 22, 20, 32, 29, 34, 31, 35, 33, 30, 28, 37, 36],
  [1, 4, 2, 3, 11, 8, 6, 15, 14, 5, 13, 10, 17, 16, 7, 9, 12, 18, 20, 28, 22, 29, 30, 19, 23, 31, 32, 25, 21, 33, 24, 34, 26, 36, 37, 35]]

theorem del26 : DelOK 26 D26 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 28 of Table 1. -/
def D27 : List (List Nat) := [
  [2, 3, 1, 8, 6, 4, 15, 10, 5, 17, 16, 12, 7, 19, 18, 13, 9, 21, 20, 14, 11, 23, 22, 32, 30, 31, 25, 33, 29, 27, 24, 34, 26, 37, 36, 35],
  [1, 4, 3, 6, 2, 11, 13, 8, 14, 9, 12, 7, 10, 5, 22, 20, 18, 16, 26, 24, 15, 27, 17, 29, 30, 25, 23, 19, 31, 32, 21, 35, 33, 36, 34, 37],
  [1, 3, 5, 7, 2, 9, 4, 11, 10, 12, 6, 8, 14, 13, 21, 19, 16, 23, 24, 18, 26, 25, 17, 20, 15, 27, 22, 29, 34, 33, 31, 35, 30, 36, 32, 37]]

theorem del27 : DelOK 27 D27 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 29 of Table 1. -/
def D28 : List (List Nat) := [
  [2, 3, 1, 9, 4, 11, 12, 10, 6, 13, 8, 14, 5, 7, 22, 16, 24, 23, 18, 26, 25, 20, 15, 28, 27, 17, 30, 19, 31, 21, 35, 33, 36, 34, 32, 37],
  [1, 4, 3, 6, 2, 8, 15, 5, 14, 10, 16, 17, 7, 12, 19, 18, 11, 13, 9, 20, 26, 27, 24, 25, 23, 22, 32, 21, 34, 33, 31, 35, 30, 28, 37, 36],
  [1, 3, 7, 5, 2, 8, 9, 6, 4, 13, 10, 12, 21, 19, 20, 17, 18, 11, 15, 16, 14, 28, 22, 30, 23, 31, 32, 25, 33, 24, 27, 34, 26, 36, 37, 35]]

theorem del28 : DelOK 28 D28 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 30 of Table 1. -/
def D29 : List (List Nat) := [
  [2, 1, 4, 3, 11, 8, 6, 15, 14, 5, 10, 17, 16, 12, 7, 19, 18, 13, 9, 20, 22, 29, 23, 32, 31, 25, 27, 21, 33, 24, 34, 28, 26, 37, 36, 35],
  [3, 1, 6, 4, 2, 13, 10, 12, 8, 15, 9, 5, 7, 20, 18, 16, 14, 11, 26, 28, 24, 27, 21, 25, 23, 22, 17, 29, 19, 34, 31, 35, 33, 36, 32, 37],
  [1, 3, 7, 5, 2, 9, 8, 4, 12, 10, 6, 13, 21, 19, 17, 11, 14, 22, 16, 23, 24, 18, 25, 26, 20, 15, 32, 33, 27, 31, 29, 35, 28, 36, 34, 37]]

theorem del29 : DelOK 29 D29 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 31 of Table 1. -/
def D30 : List (List Nat) := [
  [2, 3, 1, 9, 4, 11, 12, 10, 6, 13, 8, 14, 7, 5, 21, 19, 16, 23, 24, 18, 26, 25, 20, 15, 27, 28, 22, 17, 29, 35, 33, 30, 36, 34, 32, 37],
  [1, 4, 3, 6, 2, 8, 15, 5, 10, 17, 16, 7, 12, 18, 19, 13, 9, 20, 21, 14, 11, 22, 23, 32, 25, 33, 29, 27, 24, 34, 30, 26, 35, 28, 37, 36],
  [1, 3, 5, 7, 2, 8, 6, 4, 14, 13, 10, 12, 17, 11, 9, 22, 15, 20, 18, 16, 28, 30, 26, 27, 29, 24, 25, 23, 19, 32, 21, 34, 33, 36, 37, 35]]

theorem del30 : DelOK 30 D30 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 32 of Table 1. -/
def D31 : List (List Nat) := [
  [2, 3, 1, 5, 8, 6, 4, 10, 17, 16, 12, 7, 19, 18, 9, 13, 21, 20, 14, 11, 26, 24, 22, 15, 29, 27, 25, 23, 34, 33, 31, 35, 30, 28, 37, 36],
  [1, 4, 3, 6, 2, 8, 15, 11, 14, 13, 9, 10, 12, 7, 5, 21, 22, 19, 20, 17, 18, 16, 28, 30, 23, 31, 25, 33, 27, 29, 24, 34, 26, 36, 37, 35],
  [1, 3, 7, 5, 2, 9, 4, 11, 12, 10, 6, 13, 8, 14, 16, 23, 24, 18, 25, 26, 15, 20, 27, 28, 22, 17, 29, 30, 19, 31, 21, 35, 33, 36, 34, 37]]

theorem del31 : DelOK 31 D31 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 33 of Table 1. -/
def D32 : List (List Nat) := [
  [2, 3, 1, 5, 8, 6, 4, 15, 10, 17, 16, 12, 7, 19, 18, 9, 13, 20, 21, 14, 11, 23, 22, 32, 28, 30, 31, 27, 29, 25, 24, 34, 26, 37, 36, 35],
  [1, 4, 3, 5, 6, 2, 11, 8, 14, 13, 9, 10, 12, 7, 21, 22, 19, 16, 24, 23, 18, 26, 25, 17, 20, 15, 29, 27, 34, 31, 35, 30, 28, 36, 32, 37],
  [1, 3, 7, 2, 9, 4, 11, 12, 10, 6, 13, 8, 14, 15, 5, 20, 18, 16, 26, 27, 28, 24, 25, 22, 17, 29, 30, 23, 19, 31, 32, 21, 35, 36, 34, 37]]

theorem del32 : DelOK 32 D32 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 34 of Table 1. -/
def D33 : List (List Nat) := [
  [2, 3, 1, 8, 6, 4, 11, 14, 13, 9, 12, 7, 10, 5, 21, 16, 24, 23, 18, 26, 25, 20, 15, 27, 28, 22, 17, 29, 30, 19, 31, 35, 33, 36, 32, 37],
  [1, 4, 3, 6, 2, 8, 15, 5, 10, 17, 16, 7, 12, 19, 18, 9, 13, 21, 20, 14, 11, 25, 22, 23, 32, 33, 31, 29, 27, 26, 24, 35, 30, 28, 37, 36],
  [1, 3, 5, 7, 2, 9, 4, 11, 10, 12, 6, 13, 8, 14, 19, 22, 17, 20, 15, 18, 16, 28, 30, 24, 26, 27, 29, 23, 31, 32, 25, 21, 33, 36, 37, 35]]

theorem del33 : DelOK 33 D33 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 35 of Table 1. -/
def D34 : List (List Nat) := [
  [2, 3, 1, 4, 11, 8, 6, 15, 14, 10, 5, 17, 16, 12, 7, 19, 18, 13, 9, 20, 26, 28, 22, 30, 29, 23, 31, 32, 25, 21, 33, 27, 24, 36, 34, 37],
  [1, 4, 2, 3, 9, 12, 10, 6, 13, 5, 7, 8, 19, 20, 17, 18, 15, 16, 14, 11, 24, 27, 25, 23, 22, 32, 31, 21, 33, 29, 34, 30, 28, 26, 37, 36],
  [1, 3, 7, 5, 6, 2, 8, 9, 4, 13, 10, 12, 21, 11, 14, 22, 16, 23, 24, 18, 25, 26, 20, 15, 27, 28, 17, 29, 30, 19, 34, 33, 31, 36, 32, 37]]

theorem del34 : DelOK 34 D34 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 36 of Table 1. -/
def D35 : List (List Nat) := [
  [2, 3, 1, 9, 4, 11, 12, 6, 13, 8, 15, 14, 10, 5, 16, 7, 24, 18, 26, 25, 20, 27, 28, 22, 17, 29, 30, 23, 19, 31, 32, 21, 35, 34, 33, 37],
  [1, 3, 7, 5, 6, 2, 8, 4, 15, 10, 12, 19, 18, 13, 9, 21, 20, 14, 11, 22, 16, 28, 23, 17, 32, 30, 31, 27, 29, 25, 33, 24, 34, 26, 37, 35],
  [1, 4, 2, 3, 5, 10, 8, 6, 17, 16, 11, 14, 7, 9, 13, 12, 21, 23, 19, 22, 20, 18, 25, 26, 24, 15, 33, 29, 27, 34, 31, 35, 30, 32, 28, 37]]

theorem del35 : DelOK 35 D35 := by decide +kernel

/-- Three linear orders of P37 - x for x = element 37 of Table 1. -/
def D36 : List (List Nat) := [
  [2, 3, 1, 9, 4, 12, 7, 10, 5, 8, 6, 18, 16, 14, 11, 13, 24, 26, 21, 25, 23, 22, 20, 15, 28, 27, 19, 17, 29, 34, 31, 35, 30, 33, 36, 32],
  [1, 4, 2, 3, 11, 6, 13, 8, 15, 14, 10, 5, 17, 16, 7, 12, 18, 9, 20, 27, 28, 22, 30, 26, 29, 19, 23, 32, 31, 25, 21, 33, 24, 36, 35, 34],
  [1, 3, 5, 6, 7, 2, 8, 4, 10, 17, 12, 19, 9, 15, 13, 21, 20, 11, 14, 22, 16, 23, 24, 18, 25, 32, 33, 30, 31, 29, 27, 34, 26, 35, 28, 36]]

theorem del36 : DelOK 36 D36 := by decide +kernel

/-- The table x |-> the three linear orders of P37 - x. -/
def Dtab : Fin 37 -> List (List Nat) := ![D0, D1, D2, D3, D4, D5, D6, D7, D8, D9, D10, D11, D12,
  D13, D14, D15, D16, D17, D18, D19, D20, D21, D22, D23, D24, D25, D26, D27, D28, D29, D30, D31,
  D32, D33, D34, D35, D36]

theorem delOK_all : forall x : Fin 37, DelOK x.val (Dtab x) := by
  intro x
  fin_cases x
  . exact del0
  . exact del1
  . exact del2
  . exact del3
  . exact del4
  . exact del5
  . exact del6
  . exact del7
  . exact del8
  . exact del9
  . exact del10
  . exact del11
  . exact del12
  . exact del13
  . exact del14
  . exact del15
  . exact del16
  . exact del17
  . exact del18
  . exact del19
  . exact del20
  . exact del21
  . exact del22
  . exact del23
  . exact del24
  . exact del25
  . exact del26
  . exact del27
  . exact del28
  . exact del29
  . exact del30
  . exact del31
  . exact del32
  . exact del33
  . exact del34
  . exact del35
  . exact del36

theorem mem_r3 (k : Fin 3) : Membership.mem (List.range 3) k.val := List.mem_range.2 k.isLt
theorem mem_r37 (y : Fin 37) : Membership.mem (List.range 37) y.val := List.mem_range.2 y.isLt

/-- Theorem A, deletions: for every x, P37 - x has a realizer of size 3 and none of size at
most 2, so dim (P37 - x) = 3. -/
theorem P37_delete_dim3 (x : Fin 37) :
    DimLE (ltDel x) 3 /\ forall k, k < 3 -> Not (DimLE (ltDel x) k) := by
  have hD := delOK_all x
  have hne : forall y : {y : Fin 37 // Ne y x}, Not (y.1.val = x.val) :=
    fun y h => y.2 (Fin.ext h)
  refine And.intro ?_ ?_
  . refine Exists.intro (fun k y z => dpos (Dtab x) k.val y.1.val < dpos (Dtab x) k.val z.1.val)
      (And.intro ?_ ?_)
    . intro k
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
      . intro y h; exact lt_irrefl _ h
      . intro y z w h1 h2; exact lt_trans h1 h2
      . intro y z hyz
        rcases lt_trichotomy (dpos (Dtab x) k.val y.1.val) (dpos (Dtab x) k.val z.1.val)
          with h | h | h
        . exact Or.inl h
        . exact absurd (Subtype.ext (Fin.ext (hD.2.1 k.val (mem_r3 k) y.1.val (mem_r37 y.1)
            z.1.val (mem_r37 z.1) (hne y) (hne z) h))) hyz
        . exact Or.inr h
      . intro y z h
        exact hD.2.2.1 k.val (mem_r3 k) y.1.val (mem_r37 y.1) z.1.val (mem_r37 z.1) (hne y)
          (hne z) h
    . intro y z
      refine Iff.intro (fun h k => hD.2.2.1 k.val (mem_r3 k) y.1.val (mem_r37 y.1) z.1.val
        (mem_r37 z.1) (hne y) (hne z) h) (fun h => ?_)
      apply hD.2.2.2 y.1.val (mem_r37 y.1) z.1.val (mem_r37 z.1) (hne y) (hne z)
      intro k hk
      exact h (Fin.mk k (List.mem_range.1 hk))
  . intro k hk
    rcases C1_C2_cover x with h | h
    . exact del_no_small_realizer x C1 C1_C2_odd.1 h k (by omega)
    . exact del_no_small_realizer x C2 C1_C2_odd.2 h k (by omega)

end HA05Del

#print axioms HA05Del.C1_C2_odd
#print axioms HA05Del.delOK_all
#print axioms HA05Del.P37_delete_dim3
