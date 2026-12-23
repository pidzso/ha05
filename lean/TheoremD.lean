/-
TheoremD.lean: Theorem D of "Interval orders with interval lengths between 1 and t: four-dimensional examples and dimension bounds" and its consequences, for all finite interval orders.

What is formalized:
* the definitions: an interval order is a relation `lt` on a finite type with a representation by
  closed real intervals [l x, r x], l x <= r x, such that x < y iff r x < l y (`IsIntervalOrder`);
  the class C(t) adds that all lengths r x - l x lie in [1, t] (`InC`); linear extensions,
  realizers and `DimLE lt k` (there is a realizer of size k) as in P37.lean; an induced
  `k + 1` is a k-element chain and an element distinct from and incomparable to each of its
  elements (`HasChainPlusOne`); ranks are defined by the paper's identity
  rank x = 1 + max {rank z : z < x} (max of the empty set 0) (`rank_eq`), and `rank_eq_iff` shows
  that rank x = i iff x is minimal among the elements of rank >= i, the recursive definition of
  the ranking partition A_1, A_2, ...; the height is the largest rank.
* `lemma_noplus` (Lemma 2.7): an order in C(t) contains no induced (ceil t + 2) + 1.
* `lemma_ranks` (Lemma 6.1, for k >= 2), `lemma_critrank` (Lemma 6.2), `lemma_critical_strict`
  (Lemma 2.2, for a family of at least one linear extension).
* `theoremD` (Theorem D): an interval order with no induced (s + 2) + 1 and subsets S_1, ..., S_h of
  an m-element set (h the height, m >= 1) with S_i not contained in S_j whenever 0 < j - i <= s has
  a realizer of size m + 1.
* `prop_g_a` (Proposition 6.4(a)): for every m there is an infinite (m, C(m, floor(m/2)) - 1)-
  sequence; `seq45_ok` and `seq510_ok`: the two explicit periodic sequences of the paper are an
  infinite (4,5)-sequence and an infinite (5,10)-sequence.
* `corollary_B`, `corB_5`, `corB_6`, `corB_7` (Corollary 6.6): if an infinite (m, s)-sequence
  exists, m >= 1, with ceil t <= s, then every order in C(t) has dim <= m + 1; in particular
  dim <= 5 on C(t) for t <= 5, dim <= 6 for t <= 10, dim <= 7 for t <= 19.
* `corD_3`, `corD_5` (Corollary 6.9): orders in C(3) of height <= 10, and in C(5) of height <= 8,
  have dim <= 4 (with explicit (3,3)- and (3,5)-sequences of lengths 10 and 8).

Not formalized: Proposition 6.4(b) (the exact values of g and H, a computer search), Corollary 6.7
(it rests on Theorem 3.3 of Biro and Wan), Proposition 6.8 (it rests on a theorem of Trotter),
Remarks 6.3 and 6.5.
-/
import Mathlib

set_option Elab.async false

namespace HA05D

/-! ### Linear extensions, realizers and dimension -/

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

/-! ### Interval orders, the classes C(t), induced chains plus a point -/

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

/-- The interval order of the intervals [l x, r x]. -/
def iv (l r : X -> Real) (x y : X) : Prop := r x < l y

/-! ### Ranks -/

/-- The strict down-set Dn(x). -/
noncomputable def Dn (lt : X -> X -> Prop) (x : X) : Finset X := by
  classical exact Finset.univ.filter (fun z => lt z x)

theorem mem_Dn (lt : X -> X -> Prop) (x z : X) : Membership.mem (Dn lt x) z <-> lt z x := by
  classical
  unfold Dn
  simp

/-- The rank, by well-founded recursion: rank x = 1 + max {rank z : z < x}. -/
noncomputable def rank0 (lt : X -> X -> Prop) (hwf : WellFounded lt) : X -> Nat :=
  hwf.fix (fun x rec => 1 + (Dn lt x).attach.sup (fun z => rec z.1 ((mem_Dn lt x z.1).1 z.2)))

/-- The rank of an element of a well-founded relation (0 if `lt` is not well-founded; every
strict order on a finite type is well-founded). -/
noncomputable def rank (lt : X -> X -> Prop) : X -> Nat := by
  classical exact if h : WellFounded lt then rank0 lt h else fun _ => 0

/-- The height: the largest rank. -/
noncomputable def height (lt : X -> X -> Prop) : Nat := Finset.univ.sup (rank lt)

/-- The identity of Section 2: rank x = 1 + max {rank z : z < x}, the maximum of the empty set being
0. -/
theorem rank_eq (lt : X -> X -> Prop) (hwf : WellFounded lt) (x : X) :
    rank lt x = 1 + (Dn lt x).sup (rank lt) := by
  classical
  have h : rank lt = rank0 lt hwf := by unfold rank; simp [hwf]
  rw [h, rank0, WellFounded.fix_eq]
  congr 1
  exact Finset.sup_attach (Dn lt x) (hwf.fix _)

section RankFacts

variable (lt : X -> X -> Prop) (hwf : WellFounded lt)
include hwf

theorem rank_pos (x : X) : 1 <= rank lt x := by
  rw [rank_eq lt hwf x]; omega

theorem rank_lt {z x : X} (h : lt z x) : rank lt z < rank lt x := by
  rw [rank_eq lt hwf x]
  have : rank lt z <= (Dn lt x).sup (rank lt) := Finset.le_sup ((mem_Dn lt x z).2 h)
  omega

/-- The ranking partition: for i >= 1, rank x = i iff rank x >= i and every element below x has
rank < i, that is, x is a minimal element of P minus the elements of the ranks A_1, ..., A_(i-1). -/
theorem rank_eq_iff (x : X) (i : Nat) (hi : 1 <= i) :
    rank lt x = i <-> (i <= rank lt x /\ forall z, lt z x -> rank lt z < i) := by
  constructor
  . intro h
    refine And.intro (le_of_eq h.symm) (fun z hz => ?_)
    rw [<- h]
    exact rank_lt lt hwf hz
  . intro h
    have hs : (Dn lt x).sup (rank lt) < i := by
      rw [Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; omega)]
      intro z hz
      exact h.2 z ((mem_Dn lt x z).1 hz)
    have := rank_eq lt hwf x
    omega

theorem rank_mono_of_Dn {a b : X} (h : forall z, lt z a -> lt z b) : rank lt a <= rank lt b := by
  rw [rank_eq lt hwf a, rank_eq lt hwf b]
  have : (Dn lt a).sup (rank lt) <= (Dn lt b).sup (rank lt) := by
    apply Finset.sup_mono
    intro z hz
    exact (mem_Dn lt b z).2 (h z ((mem_Dn lt a z).1 hz))
  omega

theorem rank_pred {y : X} (h : 2 <= rank lt y) : exists z, lt z y /\ rank lt z + 1 = rank lt y := by
  have hy := rank_eq lt hwf y
  by_cases hne : (Dn lt y).Nonempty
  . have e := Finset.exists_mem_eq_sup (Dn lt y) hne (rank lt)
    have hz := e.choose_spec.1
    have hzs := e.choose_spec.2
    exact Exists.intro e.choose (And.intro ((mem_Dn lt y e.choose).1 hz) (by omega))
  . rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sup_empty] at hy
    simp at hy
    omega

/-- Below an element of rank i + n there is a chain w_0 < ... < w_n = y with rank w_v = i + v. -/
theorem chain_down (i : Nat) (hi : 1 <= i) : forall n : Nat, forall y : X, rank lt y = i + n ->
    exists w : Nat -> X, w n = y /\ (forall v, v <= n -> rank lt (w v) = i + v) /\
      (forall v, v < n -> lt (w v) (w (v + 1))) := by
  intro n
  induction n with
  | zero =>
    intro y hy
    refine Exists.intro (fun _ => y) (And.intro rfl (And.intro ?_ ?_))
    . intro v hv
      have hv0 : v = 0 := by omega
      rw [hv0]
      exact hy
    . intro v hv
      omega
  | succ n ih =>
    intro y hy
    have e := rank_pred lt hwf (y := y) (by omega)
    cases e with
    | intro z hz =>
      have hrz : rank lt z = i + n := by omega
      cases ih z hrz with
      | intro w' hw' =>
        refine Exists.intro (fun v => if v = n + 1 then y else w' v) (And.intro ?_ (And.intro ?_ ?_))
        . simp
        . intro v hv
          by_cases hv' : v = n + 1
          . simp only [hv', ite_true]
            rw [hy]
          . simp only [hv', ite_false]
            exact hw'.2.1 v (by omega)
        . intro v hv
          by_cases hvn : v = n
          . have h1 : Not (n = n + 1) := by omega
            simp only [hvn, h1, ite_true, ite_false]
            rw [hw'.1]
            exact hz.1
          . have h1 : Not (v = n + 1) := by omega
            have h2 : Not (v + 1 = n + 1) := by omega
            simp only [h1, h2, ite_false]
            exact hw'.2.2 v (by omega)

end RankFacts

omit [Fintype X] in
theorem chain_trans (lt : X -> X -> Prop) (htr : forall x y z, lt x y -> lt y z -> lt x z)
    (w : Nat -> X) (n : Nat) (hw : forall v, v < n -> lt (w v) (w (v + 1))) :
    forall b a, a < b -> b <= n -> lt (w a) (w b) := by
  intro b
  induction b with
  | zero => intro a h; omega
  | succ b ih =>
    intro a hab hbn
    by_cases hab' : a = b
    . rw [hab']; exact hw b (by omega)
    . exact htr _ _ _ (ih a (by omega) (by omega)) (hw b (by omega))

/-! ### Lemma 6.1, Lemma 6.2, Lemma 2.2 -/

/-- Lemma 6.1 (for k >= 2; the paper states it for k >= 3): with no induced k + 1, if
rank y >= rank x + k - 1 then x < y. -/
theorem lemma_ranks (lt : X -> X -> Prop) (htr : forall x y z, lt x y -> lt y z -> lt x z)
    (hwf : WellFounded lt) (k : Nat) (hk : 2 <= k) (hfree : Not (HasChainPlusOne lt k))
    (x y : X) (h : rank lt x + (k - 1) <= rank lt y) : lt x y := by
  by_contra hxy
  apply hfree
  have hi := rank_pos lt hwf x
  have e := chain_down lt hwf (rank lt x) hi (rank lt y - rank lt x) y (by omega)
  cases e with
  | intro w hw =>
    have hct := chain_trans lt htr w (rank lt y - rank lt x) hw.2.2
    refine Exists.intro (fun v : Fin k => w v.val) (And.intro ?_ (Exists.intro x ?_))
    . intro a b hab
      exact hct b.val a.val hab (by omega)
    . intro v
      show Ne x (w v.val) /\ Not (lt x (w v.val)) /\ Not (lt (w v.val) x)
      have hrv := hw.2.1 v.val (by omega)
      have hbelow : v.val = rank lt y - rank lt x \/ lt (w v.val) y := by
        by_cases hvn : v.val = rank lt y - rank lt x
        . exact Or.inl hvn
        . right
          rw [<- hw.1]
          exact hct _ v.val (by omega) le_rfl
      refine And.intro ?_ (And.intro ?_ ?_)
      . intro heq
        by_cases hv0 : v.val = 0
        . apply hxy
          have h0 : lt (w 0) (w (rank lt y - rank lt x)) := hct _ 0 (by omega) le_rfl
          rw [hw.1] at h0
          rw [heq, hv0]
          exact h0
        . have := congrArg (rank lt) heq
          omega
      . intro hlt
        apply hxy
        rcases hbelow with hb | hb
        . rw [hb, hw.1] at hlt; exact hlt
        . exact htr _ _ _ hlt hb
      . intro hlt
        have := rank_lt lt hwf hlt
        omega

/-- `(a, b)` is a critical pair: distinct, incomparable, Dn(a) in Dn(b) and Up(b) in Up(a). -/
def IsCrit (lt : X -> X -> Prop) (a b : X) : Prop :=
  Ne a b /\ Not (lt a b) /\ Not (lt b a) /\ (forall z, lt z a -> lt z b) /\
    (forall z, lt b z -> lt a z)

/-- Lemma 6.2: for a critical pair (a, b), rank a <= rank b. -/
theorem lemma_critrank (lt : X -> X -> Prop) (hwf : WellFounded lt) (a b : X)
    (h : IsCrit lt a b) : rank lt a <= rank lt b :=
  rank_mono_of_Dn lt hwf h.2.2.2.1

omit [Fintype X] in
/-- In a realizer, every incomparable pair is reversed by some member. -/
theorem reversed_of_realizer {k : Nat} {lt : X -> X -> Prop}
    {L : Fin k -> X -> X -> Prop} (hL : IsRealizer lt L) (a b : X) (hab : Ne a b)
    (hn : Not (lt a b)) : exists i, L i b a := by
  by_contra hne
  apply hn
  apply (hL.2 a b).2
  intro i
  rcases (hL.1 i).2.2.1 a b hab with h | h
  . exact h
  . exact absurd (Exists.intro i h) hne

/-- Lemma 2.2: a family of K >= 1 linear extensions of a strict order on a finite set is a
realizer iff it reverses every critical pair. (`rho` is any function strictly increasing along
`lt`, for instance the rank; it is used to pick minimal and maximal elements.) -/
theorem lemma_critical {K : Nat} (hK : 0 < K) (lt : X -> X -> Prop)
    (htr : forall x y z, lt x y -> lt y z -> lt x z) (rho : X -> Nat)
    (hrho : forall x y, lt x y -> rho x < rho y) (L : Fin K -> X -> X -> Prop)
    (hL : forall i, IsLinExt lt (L i)) :
    IsRealizer lt L <-> forall a b, IsCrit lt a b -> exists i, L i b a := by
  constructor
  . intro hR a b hc
    exact reversed_of_realizer hR a b hc.1 hc.2.1
  intro hcrit
  refine And.intro hL (fun x y => Iff.intro (fun h i => (hL i).2.2.2 x y h) (fun h => ?_))
  classical
  by_contra hn
  have i0 : Fin K := Fin.mk 0 hK
  have hxy : Ne x y := by
    intro e
    rw [e] at h
    exact (hL i0).1 y (h i0)
  have hyx : Not (lt y x) := fun h' => (hL i0).1 x ((hL i0).2.1 _ _ _ (h i0) ((hL i0).2.2.2 _ _ h'))
  -- a: a minimal element below or equal to x and incomparable to y
  let S := Finset.univ.filter
    (fun a => (a = x \/ lt a x) /\ (Ne a y /\ Not (lt a y) /\ Not (lt y a)))
  have hxS : Membership.mem S x := Finset.mem_filter.2
    (And.intro (Finset.mem_univ x) (And.intro (Or.inl rfl) (And.intro hxy (And.intro hn hyx))))
  have ea := Finset.exists_min_image S rho (Exists.intro x hxS)
  have haS := (Finset.mem_filter.1 ea.choose_spec.1).2
  have hamin := ea.choose_spec.2
  generalize ea.choose = a at haS hamin
  have hax : forall z, lt z a -> lt z x := by
    intro z hz
    rcases haS.1 with e | e
    . rw [<- e]; exact hz
    . exact htr _ _ _ hz e
  have hDn_ay : forall z, lt z a -> lt z y := by
    intro z hz
    by_contra hzy
    have hzS : Membership.mem S z := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine And.intro (Or.inr (hax z hz)) (And.intro ?_ (And.intro hzy ?_))
      . intro e; rw [e] at hz; exact hyx (hax y hz)
      . intro hyz; exact hyx (hax y (htr _ _ _ hyz hz))
    have h1 := hamin z hzS
    have h2 := hrho z a hz
    omega
  -- b: a maximal element above or equal to y and incomparable to a
  let T := Finset.univ.filter
    (fun b => (b = y \/ lt y b) /\ (Ne a b /\ Not (lt a b) /\ Not (lt b a)))
  have hyT : Membership.mem T y := Finset.mem_filter.2
    (And.intro (Finset.mem_univ y) (And.intro (Or.inl rfl) haS.2))
  have eb := Finset.exists_max_image T rho (Exists.intro y hyT)
  have hbT := (Finset.mem_filter.1 eb.choose_spec.1).2
  have hbmax := eb.choose_spec.2
  generalize eb.choose = b at hbT hbmax
  have hyb : forall z, lt b z -> lt y z := by
    intro z hz
    rcases hbT.1 with e | e
    . rw [<- e]; exact hz
    . exact htr _ _ _ e hz
  have hUp : forall z, lt b z -> lt a z := by
    intro z hz
    by_contra haz
    have hzT : Membership.mem T z := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      refine And.intro (Or.inr (hyb z hz)) (And.intro ?_ (And.intro haz ?_))
      . intro e; rw [<- e] at hz; exact hbT.2.2.2 hz
      . intro hza; exact hbT.2.2.2 (htr _ _ _ hz hza)
    have h1 := hbmax z hzT
    have h2 := hrho b z hz
    omega
  have hDn : forall z, lt z a -> lt z b := by
    intro z hz
    rcases hbT.1 with e | e
    . rw [e]; exact hDn_ay z hz
    . exact htr _ _ _ (hDn_ay z hz) e
  have hc : IsCrit lt a b := And.intro hbT.2.1 (And.intro hbT.2.2.1 (And.intro hbT.2.2.2
    (And.intro hDn hUp)))
  cases hcrit a b hc with
  | intro i hi =>
    have hLi := hL i
    -- x <_L y <=_L b <_L a <=_L x
    have s1 : L i x b := by
      rcases hbT.1 with e | e
      . rw [e]; exact h i
      . exact hLi.2.1 _ _ _ (h i) (hLi.2.2.2 _ _ e)
    have s2 : L i x a := hLi.2.1 _ _ _ s1 hi
    have s3 : L i x x := by
      rcases haS.1 with e | e
      . rw [e] at s2; exact s2
      . exact hLi.2.1 _ _ _ s2 (hLi.2.2.2 _ _ e)
    exact hLi.1 x s3

/-- Lemma 2.2 for an arbitrary strict partial order on a finite set: a family of K >= 1 linear
extensions is a realizer iff it reverses every critical pair. -/
theorem lemma_critical_strict {K : Nat} (hK : 0 < K) (lt : X -> X -> Prop)
    (hirr : forall x, Not (lt x x)) (htr : forall x y z, lt x y -> lt y z -> lt x z)
    (L : Fin K -> X -> X -> Prop) (hL : forall i, IsLinExt lt (L i)) :
    IsRealizer lt L <-> forall a b, IsCrit lt a b -> exists i, L i b a := by
  classical
  refine lemma_critical hK lt htr (fun x => (Finset.univ.filter (fun z => lt z x)).card) ?_ L hL
  intro x y h
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  . refine Exists.intro x (And.intro ?_ ?_)
    . simp [h]
    . simp [hirr x]
  . intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact htr _ _ _ hz h

/-! ### Theorem D -/

omit [Fintype X] in
/-- Ordering by an injective key into a linear order, strictly increasing along `lt`, gives a
linear extension of `lt`. -/
theorem linext_of_key {B : Type*} [LinearOrder B] (lt : X -> X -> Prop) (key : X -> B)
    (hinj : Function.Injective key) (hmono : forall x y, lt x y -> key x < key y) :
    IsLinExt lt (fun x y => key x < key y) := by
  refine And.intro (fun x h => lt_irrefl _ h) (And.intro (fun x y z h1 h2 => lt_trans h1 h2)
    (And.intro ?_ hmono))
  intro x y hxy
  rcases lt_trichotomy (key x) (key y) with h | h | h
  . exact Or.inl h
  . exact absurd (hinj h) hxy
  . exact Or.inr h

/-- The well-foundedness of an interval order on a finite set. -/
theorem wf_of_rep (lt : X -> X -> Prop) (l r : X -> Real) (hle : forall x, l x <= r x)
    (hrep : forall x y, lt x y <-> r x < l y) : WellFounded lt := by
  classical
  let phi : X -> Nat := fun x => (Finset.univ.filter (fun z => r z < r x)).card
  have hphi : forall x y, lt x y -> phi x < phi y := by
    intro x y h
    rw [hrep] at h
    have hxy : r x < r y := by linarith [hle y]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    . refine Exists.intro x (And.intro ?_ ?_)
      . simp [hxy]
      . simp
    . intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
  exact Subrelation.wf (fun {x y} h => hphi x y h) (measure phi).wf

/-- Theorem D. Let `lt` be an interval order of height h on a finite set with no induced
(s + 2) + 1, and let S_1, ..., S_h be subsets of an m-element set, m >= 1, with S_i not contained
in S_j whenever 0 < j - i <= s. Then `lt` has a realizer of size m + 1. (The m-element set is
`Fin m`; `S` is indexed by the natural numbers and only S_1, ..., S_h are used.) -/
theorem theoremD (lt : X -> X -> Prop) (hint : IsIntervalOrder lt) (s m : Nat) (hm : 1 <= m)
    (hfree : Not (HasChainPlusOne lt (s + 2))) (S : Nat -> Finset (Fin m))
    (hS : forall i j, 1 <= i -> i < j -> j <= height lt -> j - i <= s ->
      Not (S i <= S j)) :
    DimLE lt (m + 1) := by
  classical
  cases hint with
  | intro l hr =>
  cases hr with
  | intro r hlr =>
  have hle := hlr.1
  have hrep := hlr.2
  have htr : forall x y z, lt x y -> lt y z -> lt x z := by
    intro x y z h1 h2
    rw [hrep] at h1 h2
    rw [hrep]
    linarith [hle y]
  have hwf : WellFounded lt := wf_of_rep lt l r hle hrep
  let n := Fintype.card X
  let e := Fintype.equivFin X
  -- the key of L_c: (phi_c x, tie-breaker), phi_c x = r x if c in S_(rank x), else l x
  let key : Fin m -> X -> Lex (Prod Real Nat) := fun c x =>
    toLex (if Membership.mem (S (rank lt x)) c then r x else l x,
      (e x).val + (if Membership.mem (S (rank lt x)) c then n else 0))
  have key_inj : forall c, Function.Injective (key c) := by
    intro c x y hxy
    have h2 := congrArg (fun p => (ofLex p).2) hxy
    simp only [key, ofLex_toLex] at h2
    have hx := (e x).isLt
    have hy := (e y).isLt
    have hexy : (e x).val = (e y).val := by
      split_ifs at h2 <;> omega
    exact e.injective (Fin.ext hexy)
  have key_mono : forall c x y, lt x y -> key c x < key c y := by
    intro c x y h
    rw [hrep] at h
    show toLex _ < toLex _
    rw [Prod.Lex.toLex_lt_toLex]
    left
    show (if _ then r x else l x) < (if _ then r y else l y)
    split_ifs <;> linarith [hle x, hle y]
  let c0 : Fin m := Fin.mk 0 (by omega)
  -- the key of L_(m+1): (rank x, key of L_1 reversed)
  let keyR : X -> Lex (Prod Nat (OrderDual (Lex (Prod Real Nat)))) := fun x =>
    toLex (rank lt x, OrderDual.toDual (key c0 x))
  have keyR_inj : Function.Injective keyR := by
    intro x y hxy
    have h2 := congrArg (fun p => OrderDual.ofDual (ofLex p).2) hxy
    simp only [keyR, ofLex_toLex, OrderDual.ofDual_toDual] at h2
    exact key_inj c0 h2
  have keyR_mono : forall x y, lt x y -> keyR x < keyR y := by
    intro x y h
    show toLex _ < toLex _
    rw [Prod.Lex.toLex_lt_toLex]
    left
    exact rank_lt lt hwf h
  let Lc : Fin m -> X -> X -> Prop := fun c x y => key c x < key c y
  let LR : X -> X -> Prop := fun x y => keyR x < keyR y
  let L : Fin (m + 1) -> X -> X -> Prop := fun t =>
    Fin.lastCases LR (fun c => Lc c) t
  have hLc : forall c : Fin m, L (Fin.castSucc c) = Lc c := by
    intro c; simp only [L, Fin.lastCases_castSucc]
  have hLR : L (Fin.last m) = LR := by
    simp only [L, Fin.lastCases_last]
  have hL : forall t, IsLinExt lt (L t) := by
    intro t
    refine Fin.lastCases ?_ (fun c => ?_) t
    . rw [hLR]; exact linext_of_key lt keyR keyR_inj keyR_mono
    . rw [hLc]; exact linext_of_key lt (key c) (key_inj c) (key_mono c)
  refine Exists.intro L ((lemma_critical (by omega) lt htr (rank lt)
    (fun x y h => rank_lt lt hwf h) L hL).2 ?_)
  intro a b hc
  have hij := lemma_critrank lt hwf a b hc
  have hnear : rank lt b < rank lt a + (s + 1) := by
    by_contra hfar
    exact hc.2.1 (lemma_ranks lt htr hwf (s + 2) (by omega) hfree a b (by omega))
  have hlbra : l b <= r a := by
    have h := hc.2.1
    rw [hrep] at h
    exact not_lt.1 h
  have hn := (e b).isLt
  by_cases heq : rank lt a = rank lt b
  . rcases lt_trichotomy (key c0 b) (key c0 a) with h | h | h
    . refine Exists.intro (Fin.castSucc c0) ?_
      rw [hLc]; exact h
    . exact absurd (key_inj c0 h).symm hc.1
    . refine Exists.intro (Fin.last m) ?_
      rw [hLR]
      show toLex _ < toLex _
      rw [Prod.Lex.toLex_lt_toLex]
      right
      exact And.intro heq.symm (OrderDual.toDual_lt_toDual.2 h)
  . have hnot := hS (rank lt a) (rank lt b) (rank_pos lt hwf a) (by omega)
      (Finset.le_sup (f := rank lt) (Finset.mem_univ b)) (by omega)
    rw [Finset.not_subset] at hnot
    have hc1 := hnot.choose_spec.1
    have hc2 := hnot.choose_spec.2
    generalize hnot.choose = c at hc1 hc2
    refine Exists.intro (Fin.castSucc c) ?_
    rw [hLc]
    show toLex _ < toLex _
    rw [Prod.Lex.toLex_lt_toLex]
    simp only [hc1, hc2, ite_true, ite_false]
    rcases lt_or_eq_of_le hlbra with h | h
    . exact Or.inl h
    . exact Or.inr (And.intro h (by omega))

/-! ### Lemma 2.7 -/

omit [Fintype X] in
/-- Lemma 2.7: an order in C(t) contains no induced (ceil t + 2) + 1. -/
theorem lemma_noplus (lt : X -> X -> Prop) (t : Real) (hC : InC lt t) :
    Not (HasChainPlusOne lt (Nat.ceil t + 2)) := by
  intro hH
  cases hC with
  | intro l hr =>
  cases hr with
  | intro r hlr =>
  cases hH with
  | intro w hw =>
  cases hw.2 with
  | intro z hz =>
  have hlen := hlr.1
  have hrep := hlr.2
  have hch : forall i j : Fin (Nat.ceil t + 2), i < j -> r (w i) < l (w j) :=
    fun i j h => (hrep _ _).1 (hw.1 i j h)
  have hz' : forall i, l (w i) <= r z /\ l z <= r (w i) := by
    intro i
    have h1 := (hz i).2.1
    have h2 := (hz i).2.2
    rw [hrep] at h1 h2
    exact And.intro (not_lt.1 h1) (not_lt.1 h2)
  have hzl := hlen z
  have hct : t <= ((Nat.ceil t : Nat) : Real) := Nat.le_ceil t
  have hc1 : 0 < Nat.ceil t := Nat.ceil_pos.2 (by linarith [hzl.1, hzl.2])
  generalize Nat.ceil t = c at *
  cases c with
  | zero => omega
  | succ c' =>
  -- w_1, ..., w_(c'+1) are disjoint intervals of length >= 1, left of each other
  have key : forall j : Nat, forall h : j + 1 < c' + 1 + 2,
      l (w (Fin.mk 1 (by omega))) + ((j : Real) + 1) <= r (w (Fin.mk (j + 1) h)) := by
    intro j
    induction j with
    | zero =>
      intro h
      have h1 := (hlen (w (Fin.mk 1 h))).1
      show l (w (Fin.mk 1 _)) + (((0 : Nat) : Real) + 1) <= r (w (Fin.mk 1 h))
      push_cast
      linarith
    | succ j ih =>
      intro h
      have ih' := ih (by omega)
      have h1 := (hlen (w (Fin.mk (j + 1 + 1) h))).1
      have h2 := hch (Fin.mk (j + 1) (by omega)) (Fin.mk (j + 1 + 1) h) (Fin.mk_lt_mk.2 (by omega))
      push_cast
      linarith
  have k1 := key c' (by omega)
  have k2 := hch (Fin.mk (c' + 1) (by omega)) (Fin.mk (c' + 2) (by omega)) (Fin.mk_lt_mk.2 (by omega))
  have k3 := (hz' (Fin.mk (c' + 2) (by omega))).1
  have k4 := hch (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega)) (Fin.mk_lt_mk.2 (by omega))
  have k5 := (hz' (Fin.mk 0 (by omega))).2
  push_cast at hct k1
  linarith [hzl.2]

/-! ### (m, s)-sequences, Proposition 6.4(a) -/

/-- An infinite (m, s)-sequence: S_i not contained in S_j whenever 0 < j - i <= s. -/
def IsSeq (m s : Nat) (S : Nat -> Finset (Fin m)) : Prop :=
  forall i j, i < j -> j - i <= s -> Not (S i <= S j)

/-- A periodic sequence is an (m, s)-sequence if one period passes the check. -/
theorem periodic_seq (m s p : Nat) (hp : 0 < p) (T : Nat -> Finset (Fin m))
    (hchk : forall a, a < p -> forall d, d < s ->
      Not (T a <= T ((a + d + 1) % p))) :
    IsSeq m s (fun i => T (i % p)) := by
  intro i j hij hd
  have e : j % p = (i % p + (j - i - 1) + 1) % p := by
    rw [Nat.add_assoc, Nat.mod_add_mod]
    congr 1
    omega
  show Not (T (i % p) <= T (j % p))
  rw [e]
  exact hchk (i % p) (Nat.mod_lt _ hp) (j - i - 1) (by omega)

/-- Proposition 6.4(a): a periodic listing of the floor(m/2)-subsets of [m] is an infinite
(m, C(m, floor(m/2)) - 1)-sequence. -/
theorem prop_g_a (m : Nat) : exists S : Nat -> Finset (Fin m), IsSeq m (Nat.choose m (m / 2) - 1) S := by
  classical
  let A := Finset.powersetCard (m / 2) (Finset.univ : Finset (Fin m))
  have hM : A.toList.length = Nat.choose m (m / 2) := by
    rw [Finset.length_toList, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hMpos : 0 < A.toList.length := by
    rw [hM]; exact Nat.choose_pos (Nat.div_le_self m 2)
  refine Exists.intro (fun i => A.toList.get (Fin.mk (i % A.toList.length) (Nat.mod_lt _ hMpos))) ?_
  intro i j hij hd hsub
  have hmem : forall k, Membership.mem A (A.toList.get (Fin.mk (k % A.toList.length) (Nat.mod_lt _ hMpos))) := by
    intro k
    exact Finset.mem_toList.1 (List.get_mem _ _)
  have ci := (Finset.mem_powersetCard.1 (hmem i)).2
  have cj := (Finset.mem_powersetCard.1 (hmem j)).2
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq (cj.trans ci.symm))
  have hidx := (Finset.nodup_toList A).get_inj_iff.1 heq
  have hmod : i % A.toList.length = j % A.toList.length := congrArg Fin.val hidx
  have hdvd : Dvd.dvd A.toList.length (j - i) :=
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod.symm)
  have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

/-- The (4,5)-sequence of the proof of Proposition 6.4(a), period 6 (the set {a, b} of the paper
is {a - 1, b - 1} in `Fin 4`). -/
def T45 (a : Nat) : Finset (Fin 4) :=
  [({1, 2} : Finset (Fin 4)), {0, 2}, {0, 3}, {1, 3}, {0, 1}, {2, 3}].getD a {}

theorem seq45_ok : IsSeq 4 5 (fun i => T45 (i % 6)) :=
  periodic_seq 4 5 6 (by norm_num) T45 (by decide)

/-- The (5,10)-sequence of the proof of Proposition 6.4(a), period 12 (labels minus 1). -/
def T510 (a : Nat) : Finset (Fin 5) :=
  [({3, 4} : Finset (Fin 5)), {1, 2, 4}, {2, 4}, {0, 1, 4}, {0, 4}, {0, 1, 2}, {0, 2}, {1, 2, 3},
    {2, 3}, {0, 1, 3}, {0, 3}, {1, 3, 4}].getD a {}

theorem seq510_ok : IsSeq 5 10 (fun i => T510 (i % 12)) :=
  periodic_seq 5 10 12 (by norm_num) T510 (by decide)

/-! ### Corollaries 6.6 and 6.9 -/

omit [Fintype X] in
theorem InC.isIntervalOrder {lt : X -> X -> Prop} {t : Real} (hC : InC lt t) :
    IsIntervalOrder lt := by
  cases hC with
  | intro l hr =>
  cases hr with
  | intro r hlr =>
  exact Exists.intro l (Exists.intro r (And.intro (fun x => by linarith [(hlr.1 x).1]) hlr.2))

/-- Corollary 6.6: if there is an infinite (m, s)-sequence, m >= 1, and ceil t <= s, then every
order in C(t) has a realizer of size m + 1. -/
theorem corollary_B (m s : Nat) (hm : 1 <= m) (S : Nat -> Finset (Fin m)) (hS : IsSeq m s S)
    (t : Real) (hts : Nat.ceil t <= s) (lt : X -> X -> Prop) (hC : InC lt t) :
    DimLE lt (m + 1) :=
  theoremD lt hC.isIntervalOrder (Nat.ceil t) m hm (lemma_noplus lt t hC) S
    (fun i j _ hij _ hd => hS i j hij (by omega))

/-- Corollary 6.6: dim <= 5 on C(t) for t <= 5. -/
theorem corB_5 (t : Real) (ht : t <= 5) (lt : X -> X -> Prop) (hC : InC lt t) : DimLE lt 5 :=
  corollary_B 4 5 (by norm_num) _ seq45_ok t (Nat.ceil_le.2 (by exact_mod_cast ht)) lt hC

/-- Corollary 6.6: dim <= 6 on C(t) for t <= 10. -/
theorem corB_6 (t : Real) (ht : t <= 10) (lt : X -> X -> Prop) (hC : InC lt t) : DimLE lt 6 :=
  corollary_B 5 10 (by norm_num) _ seq510_ok t (Nat.ceil_le.2 (by exact_mod_cast ht)) lt hC

/-- Corollary 6.6: dim <= 7 on C(t) for t <= 19 (from Proposition 6.4(a) with m = 6). -/
theorem corB_7 (t : Real) (ht : t <= 19) (lt : X -> X -> Prop) (hC : InC lt t) : DimLE lt 7 := by
  have e := prop_g_a 6
  have h19 : Nat.choose 6 (6 / 2) - 1 = 19 := by decide
  rw [h19] at e
  exact corollary_B 6 19 (by norm_num) e.choose e.choose_spec t
    (Nat.ceil_le.2 (by exact_mod_cast ht)) lt hC

/-- A (3,3)-sequence of length 10 (S_1, ..., S_10; labels minus 1). -/
def S33 (i : Nat) : Finset (Fin 3) :=
  [({0, 1, 2} : Finset (Fin 3)), {0, 1}, {0, 2}, {1, 2}, {2}, {0, 1}, {0}, {1}, {2}, {}].getD (i - 1) {}

/-- A (3,5)-sequence of length 8 (S_1, ..., S_8; labels minus 1). -/
def S35 (i : Nat) : Finset (Fin 3) :=
  [({0, 1, 2} : Finset (Fin 3)), {0, 1}, {0, 2}, {0}, {1, 2}, {1}, {2}, {}].getD (i - 1) {}

theorem S33_ok : forall i j : Fin 11, 1 <= i.val -> i.val < j.val -> j.val - i.val <= 3 ->
    Not (S33 i.val <= S33 j.val) := by
  decide

theorem S35_ok : forall i j : Fin 9, 1 <= i.val -> i.val < j.val -> j.val - i.val <= 5 ->
    Not (S35 i.val <= S35 j.val) := by
  decide

/-- Corollary 6.9: every order in C(3) of height at most 10 has a realizer of size 4. -/
theorem corD_3 (lt : X -> X -> Prop) (hC : InC lt 3) (hh : height lt <= 10) : DimLE lt 4 := by
  have h := lemma_noplus lt 3 hC
  rw [show Nat.ceil (3 : Real) = 3 by simp] at h
  exact theoremD lt hC.isIntervalOrder 3 3 (by norm_num) h S33
    (fun i j hi hij hjh hd => S33_ok (Fin.mk i (by omega)) (Fin.mk j (by omega)) hi hij hd)

/-- Corollary 6.9: every order in C(5) of height at most 8 has a realizer of size 4. -/
theorem corD_5 (lt : X -> X -> Prop) (hC : InC lt 5) (hh : height lt <= 8) : DimLE lt 4 := by
  have h := lemma_noplus lt 5 hC
  rw [show Nat.ceil (5 : Real) = 5 by simp] at h
  exact theoremD lt hC.isIntervalOrder 5 3 (by norm_num) h S35
    (fun i j hi hij hjh hd => S35_ok (Fin.mk i (by omega)) (Fin.mk j (by omega)) hi hij hd)

end HA05D

#print axioms HA05D.rank_eq
#print axioms HA05D.rank_eq_iff
#print axioms HA05D.lemma_noplus
#print axioms HA05D.lemma_ranks
#print axioms HA05D.lemma_critrank
#print axioms HA05D.lemma_critical
#print axioms HA05D.lemma_critical_strict
#print axioms HA05D.theoremD
#print axioms HA05D.prop_g_a
#print axioms HA05D.seq45_ok
#print axioms HA05D.seq510_ok
#print axioms HA05D.corollary_B
#print axioms HA05D.corB_5
#print axioms HA05D.corB_6
#print axioms HA05D.corB_7
#print axioms HA05D.corD_3
#print axioms HA05D.corD_5

/-! ### Lemma 4.5, second part: no induced 3 + 1 gives dim <= 3 -/

namespace HA05D

variable {X : Type*} [Fintype X]

/-- Lemma 4.5 (dim <= 3) and Remark 6.3: an interval order on a finite set with no induced 3 + 1
has a realizer of size 3 (Theorem D with s = 1, m = 2 and the alternating sets {0}, {1}). -/
theorem dim3_of_no31 (lt : X -> X -> Prop) (hint : IsIntervalOrder lt)
    (hfree : Not (HasChainPlusOne lt 3)) : DimLE lt 3 := by
  refine theoremD lt hint 1 2 (by norm_num) hfree
    (fun i => if i % 2 = 0 then ({0} : Finset (Fin 2)) else {1}) ?_
  intro i j _ hij _ hd
  have hj : j = i + 1 := by omega
  rw [hj]
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  . have h' : (i + 1) % 2 = 1 := by omega
    rw [h, h']
    decide
  . have h' : (i + 1) % 2 = 0 := by omega
    rw [h, h']
    decide

end HA05D

#print axioms HA05D.dim3_of_no31
