import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
open Finset SimpleGraph

/-!
# A switching-deck spectral obstruction

The switch definition below is the definition in
lefttosolve2/open-math-agents/statements/opg-switching-reconstruction-conjecture.lean
(blob 8f28615bdb6ebf98f7fed0b08ba58247d3ba671a, statement credited to @ishaanzee).
Only this definition is copied. All arguments below are local to this file.
-/

namespace Gnomon.SwitchWalsh
def switch {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    SimpleGraph V :=
  SimpleGraph.fromRel fun x y => if x = v ∨ y = v then ¬ G.Adj x y else G.Adj x y


variable {V : Type} [Fintype V] [DecidableEq V]

def flipBit (i : V) (z : V → Bool) : V → Bool :=
  fun v => if v = i then !(z v) else z v

def invert (z : V → Bool) : V → Bool := fun v => !(z v)

omit [Fintype V] in
theorem flip_twice (i : V) : Function.Involutive (flipBit i) := by
  intro z
  funext v
  by_cases h : v = i <;> simp [flipBit, h]

omit [Fintype V] [DecidableEq V] in
theorem invert_twice : Function.Involutive (invert (V := V)) := by
  intro z
  funext v
  simp [invert]

def cut (G : SimpleGraph V) (z : V → Bool) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => if z x = z y then G.Adj x y else ¬G.Adj x y

omit [Fintype V] [DecidableEq V] in
theorem cut_adj (G : SimpleGraph V) (z : V → Bool) (x y : V) :
    (cut G z).Adj x y ↔ x ≠ y ∧ (if z x = z y then G.Adj x y else ¬G.Adj x y) := by
  rw [cut, SimpleGraph.fromRel_adj]
  rw [G.adj_comm y x]
  by_cases h : z x = z y
  · rw [if_pos h, if_pos h.symm, or_self]
  · rw [if_neg h, if_neg (Ne.symm h), or_self]

omit [Fintype V] in
theorem switch_adj (G : SimpleGraph V) [DecidableRel G.Adj] (i x y : V) :
    (switch G i).Adj x y ↔ x ≠ y ∧ (if x = i ∨ y = i then ¬G.Adj x y else G.Adj x y) := by
  rw [switch, SimpleGraph.fromRel_adj]
  rw [G.adj_comm y x]
  by_cases h : x = i ∨ y = i
  · rw [if_pos h, if_pos h.symm, or_self]
  · rw [if_neg h, if_neg (mt Or.symm h), or_self]

omit [Fintype V] [DecidableEq V] in
theorem cut_false (G : SimpleGraph V) : cut G (fun _ => false) = G := by
  ext x y
  simp only [cut_adj, if_true]
  exact and_iff_right_of_imp (fun h => h.ne)

omit [Fintype V] [DecidableEq V] in
theorem cut_invert (G : SimpleGraph V) (z : V → Bool) : cut G (invert z) = cut G z := by
  ext x y
  simp [cut_adj, invert]

omit [Fintype V] in
theorem cut_switch (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (z : V → Bool) :
    cut (switch G i) z = cut G (flipBit i z) := by
  ext x y
  by_cases e : x = y
  · subst y
    simp
  by_cases h : x = i <;> by_cases k : y = i
  · exact (e (h.trans k.symm)).elim
  all_goals
    rw [cut_adj, switch_adj, cut_adj]
    simp only [ne_eq, e, not_false_eq_true, true_and, flipBit]
  · simp only [if_pos (Or.inl h), if_pos h, if_neg k]
    cases z x <;> cases z y <;> simp
  · simp only [if_pos (Or.inr k), if_neg h, if_pos k]
    cases z x <;> cases z y <;> simp
  · simp only [if_neg (not_or_intro h k), if_neg h, if_neg k]

def move (e : V ≃ V) : (V → Bool) ≃ (V → Bool) where
  toFun z v := z (e.symm v)
  invFun z v := z (e v)
  left_inv z := by funext v; simp
  right_inv z := by funext v; simp

def cutIso {G H : SimpleGraph V} (e : G ≃g H) (z : V → Bool) :
    cut G z ≃g cut H (move e.toEquiv z) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    rw [cut_adj, cut_adj]
    simp only [move, Equiv.coe_fn_mk, Equiv.symm_apply_apply, ne_eq, Equiv.apply_eq_iff_eq]
    rw [show H.Adj (e.toEquiv x) (e.toEquiv y) ↔ G.Adj x y from e.map_rel_iff]

def sign (b : Bool) : ℤ := if b then -1 else 1

theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> decide

def walsh (s : Finset V) (z : V → Bool) : ℤ := ∏ i ∈ s, sign (z i)

omit [Fintype V] [DecidableEq V] in
theorem walsh_move (e : V ≃ V) (s : Finset V) (z : V → Bool) :
    walsh (e.finsetCongr s) (move e z) = walsh s z := by
  simp [walsh, Equiv.finsetCongr_apply, Finset.prod_map, move]

omit [Fintype V] in
theorem walsh_flip (s : Finset V) (i : V) (z : V → Bool) :
    walsh s (flipBit i z) = (if i ∈ s then -1 else 1) * walsh s z := by
  have p (j : V) : sign (flipBit i z j) = (if j = i then -1 else 1) * sign (z j) := by
    by_cases hj : j = i <;> simp [flipBit, hj, sign_not]
  simp only [walsh, p, Finset.prod_mul_distrib, Finset.prod_ite_eq']

omit [Fintype V] [DecidableEq V] in
theorem walsh_invert (s : Finset V) (z : V → Bool) :
    walsh s (invert z) = (-1 : ℤ)^s.card * walsh s z := by
  simp [walsh, invert, sign_not, Finset.prod_neg]

omit [DecidableEq V] in
theorem walsh_origin (z : V → Bool) :
    ∑ s : Finset V, walsh s z =
      if z = (fun _ => false) then (2:ℤ) ^ Fintype.card V else 0 := by
  have e := Finset.prod_one_add (f := fun i : V => sign (z i)) univ
  rw [Finset.powerset_univ] at e
  change ∑ s : Finset V, (∏ i ∈ s, sign (z i)) = _
  rw [← e]
  split_ifs with hz
  · subst z
    simp [sign, one_add_one_eq_two]
  · obtain ⟨v, hv⟩ : ∃ v, z v ≠ false := by
      by_contra! h
      exact hz (funext h)
    apply Finset.prod_eq_zero (mem_univ v)
    cases h : z v <;> simp_all [sign]

open scoped Classical

noncomputable def indicator (T G : SimpleGraph V) : ℤ :=
  if Nonempty (G ≃g T) then 1 else 0

omit [Fintype V] [DecidableEq V] in
theorem indicator_iso (T : SimpleGraph V) {G H : SimpleGraph V} (e : G ≃g H) :
    indicator T G = indicator T H := by
  have h : Nonempty (G ≃g T) ↔ Nonempty (H ≃g T) :=
    ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩
  simp only [indicator, h]

noncomputable def coeff (T G : SimpleGraph V) (s : Finset V) : ℤ :=
  ∑ z : V → Bool, walsh s z * indicator T (cut G z)

theorem coeff_iso (T : SimpleGraph V) {G H : SimpleGraph V} (e : G ≃g H) (s : Finset V) :
    coeff T H (e.toEquiv.finsetCongr s) = coeff T G s := by
  unfold coeff
  rw [← Equiv.sum_comp (move e.toEquiv)]
  apply sum_congr rfl
  intro z _
  rw [walsh_move, indicator_iso T (cutIso e z)]

def invEquiv {α : Type} (f : α → α) (h : Function.Involutive f) : α ≃ α :=
  ⟨f, f, h, h⟩

theorem exchange {α β : Type} (s : Finset α) (t : Finset β) (f : α → β → ℤ) :
    ∑ i ∈ s, ∑ j ∈ t, f i j = ∑ j ∈ t, ∑ i ∈ s, f i j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih, Finset.sum_add_distrib]

theorem coeff_switch (T G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (s : Finset V) :
    coeff T (switch G i) s = (if i ∈ s then -1 else 1) * coeff T G s := by
  unfold coeff
  rw [← Equiv.sum_comp (invEquiv (flipBit i) (flip_twice i)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  change walsh s (flipBit i z) * indicator T (cut (switch G i) (flipBit i z)) = _
  rw [cut_switch, flip_twice i z, walsh_flip, mul_assoc]

theorem coeff_invert (T G : SimpleGraph V) (s : Finset V) :
    coeff T G s = (-1 : ℤ)^s.card * coeff T G s := by
  unfold coeff
  conv_lhs => rw [← Equiv.sum_comp (invEquiv invert invert_twice)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  change walsh s (invert z) * indicator T (cut G (invert z)) = _
  rw [cut_invert, walsh_invert, mul_assoc]

theorem coeff_odd (T G : SimpleGraph V) (s : Finset V) (ho : s.card % 2 = 1) :
    coeff T G s = 0 := by
  have hw := coeff_invert T G s
  have hc : s.card = 2 * (s.card / 2) + 1 := by omega
  rw [hc, pow_succ, pow_mul] at hw
  simp at hw
  omega

theorem flip_sign_sum (s : Finset V) :
    (∑ i : V, if i ∈ s then (-1:ℤ) else 1) = (Fintype.card V : ℤ) - 2 * s.card := by
  have e (i : V) : (if i ∈ s then (-1:ℤ) else 1) = 1 - 2 * (if i ∈ s then 1 else 0) := by
    split <;> decide
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  simp

theorem coeff_eigen (T G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    ∑ i, coeff T (switch G i) s = ((Fintype.card V : ℤ) - 2 * (s.card : ℤ)) * coeff T G s := by
  simp only [coeff_switch, ← Finset.sum_mul]
  rw [flip_sign_sum]

/-- Sum characters of one weight to make the observable invariant under relabeling. -/
noncomputable def layer (T G : SimpleGraph V) (k : ℕ) : ℤ :=
  ∑ s : Finset V, if s.card = k then coeff T G s else 0

theorem layer_iso (T : SimpleGraph V) {G H : SimpleGraph V} (e : G ≃g H) (k : ℕ) :
    layer T G k = layer T H k := by
  unfold layer
  conv_rhs => rw [← Equiv.sum_comp e.toEquiv.finsetCongr]
  apply Finset.sum_congr rfl
  intro s _
  rw [coeff_iso T e]
  simp [Equiv.finsetCongr_apply]

theorem layer_eigen (T G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∑ i, layer T (switch G i) k = ((Fintype.card V : ℤ) - 2 * (k : ℤ)) * layer T G k := by
  unfold layer
  rw [exchange, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases e : s.card = k
  · simp only [e, if_true]
    rw [coeff_eigen, e]
  · simp [e]

theorem layer_odd (T G : SimpleGraph V) (k : ℕ) (hk : k % 2 = 1) :
    layer T G k = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  split_ifs with he
  · exact coeff_odd T G s (he.symm ▸ hk)
  · rfl

theorem layer_inversion (T G : SimpleGraph V) :
    ∑ k ∈ Finset.range (Fintype.card V + 1), layer T G k =
      (2:ℤ) ^ Fintype.card V * indicator T G := by
  unfold layer
  rw [exchange]
  have hi (s : Finset V) : s.card ∈ Finset.range (Fintype.card V + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s))
  simp only [Finset.sum_ite_eq, hi, if_true]
  unfold coeff
  rw [exchange]
  simp only [← Finset.sum_mul, walsh_origin, ite_mul, zero_mul]
  simp [cut_false]

/-- A matching of every switching card with its multiplicity retained. -/
def Matched (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  ∃ σ : V ≃ V, ∀ i, Nonempty (switch G i ≃g switch H (σ i))

theorem layer_equal (T G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : Matched G H) (k : ℕ) (hk : Fintype.card V ≠ 2 * k) :
    layer T G k = layer T H k := by
  obtain ⟨σ,hσ⟩ := h
  have hsum : (∑ i, layer T (switch G i) k) = ∑ i, layer T (switch H i) k := by
    conv_rhs => rw [← Equiv.sum_comp σ]
    apply Finset.sum_congr rfl
    intro i _
    exact (hσ i).elim (fun e => layer_iso T e k)
  rw [layer_eigen, layer_eigen] at hsum
  exact mul_left_cancel₀ (show (Fintype.card V:ℤ) - 2 * k ≠ 0 by omega) hsum

/-- A collision can only survive on an even middle layer of Walsh characters. -/
theorem collision_middle (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : Matched G H) (hneq : ¬Nonempty (G ≃g H)) :
    ∃ k, Fintype.card V = 2 * k ∧ k % 2 = 0 ∧ layer H G k ≠ layer H H k := by
  by_contra no
  have hall (k : ℕ) : layer H G k = layer H H k := by
    by_cases hk : Fintype.card V = 2 * k
    · by_cases hp : k % 2 = 0
      · by_contra hn
        exact no ⟨k, hk, hp, hn⟩
      · have hr : k % 2 = 1 := by omega
        rw [layer_odd _ _ _ hr, layer_odd _ _ _ hr]
    · exact layer_equal _ _ _ h k hk
  have eq := Finset.sum_congr (rfl : Finset.range (Fintype.card V + 1) =
    Finset.range (Fintype.card V + 1)) (fun k _ => hall k)
  rw [layer_inversion, layer_inversion] at eq
  have hid : Nonempty (H ≃g H) := ⟨SimpleGraph.Iso.refl⟩
  simp only [indicator, if_neg hneq, if_pos hid, mul_zero, mul_one] at eq
  exact (pow_ne_zero _ (by decide : (2:ℤ) ≠ 0)) eq.symm

theorem collision_four_dvd (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : Matched G H) (hneq : ¬Nonempty (G ≃g H)) : 4 ∣ Fintype.card V := by
  obtain ⟨k, hcard, heven, _⟩ := collision_middle G H h hneq
  omega

theorem reconstruction (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hn : ¬ 4 ∣ Fintype.card V)
    (h : ∃ σ : V ≃ V, ∀ v : V, Nonempty (switch G v ≃g switch H (σ v))) :
    Nonempty (G ≃g H) := by
  by_contra hneq
  exact hn (collision_four_dvd G H h hneq)

/-! ## The full cube function on the switching class of an arbitrary base graph -/

noncomputable local instance permFinite : Fintype (V ≃ V) :=
  Fintype.ofInjective (fun (e : V ≃ V) => (e : V → V))
    (fun _ _ h => Equiv.ext (fun x => congrFun h x))

def mapsAdj (e : V ≃ V) (A B : SimpleGraph V) : Prop :=
  ∀ x y, B.Adj (e x) (e y) ↔ A.Adj x y

/-- The number of adjacency-preserving and reflecting permutations from A to B. -/
noncomputable def mass (A B : SimpleGraph V) : ℤ :=
  ∑ e : V ≃ V, if mapsAdj e A B then (1:ℤ) else 0

omit [Fintype V] in
theorem cut_commute (A : SimpleGraph V) [DecidableRel A.Adj] (i : V) (z : V → Bool) :
    cut (switch A i) z = switch (cut A z) i := by
  ext x y
  by_cases h : x = y
  · subst y
    simp
  by_cases g : x = i ∨ y = i <;> by_cases k : z x = z y <;>
    simp [cut_adj, switch_adj, h, g, k]

omit [Fintype V] in
theorem maps_switch (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj]
    (e : V ≃ V) (i : V) :
    mapsAdj e (switch A i) B ↔ mapsAdj e A (switch B (e i)) := by
  unfold mapsAdj
  refine forall_congr' fun x => forall_congr' fun y => ?_
  by_cases h : x = y
  · subst y
    simp
  by_cases g : x = i ∨ y = i <;> simp [switch_adj, h, g]
  by_cases ha : A.Adj x y <;> simp [ha]

def precomp (e : V ≃ V) : (V ≃ V) ≃ (V ≃ V) where
  toFun f := e.trans f
  invFun f := e.symm.trans f
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

theorem mass_iso (T : SimpleGraph V) {G H : SimpleGraph V} (e : G ≃g H) :
    mass G T = mass H T := by
  unfold mass
  conv_lhs => rw [← Equiv.sum_comp (precomp e.toEquiv)]
  apply Finset.sum_congr rfl
  intro f _
  have h : mapsAdj (precomp e.toEquiv f) G T ↔ mapsAdj f H T := by
    change (∀ x y, T.Adj (f (e x)) (f (e y)) ↔ G.Adj x y) ↔ _
    constructor
    · intro he x y
      obtain ⟨a, rfl⟩ := e.surjective x
      obtain ⟨b, rfl⟩ := e.surjective y
      exact (he a b).trans e.map_rel_iff.symm
    · intro he x y
      exact (he (e x) (e y)).trans e.map_rel_iff
  simp only [h]

theorem mass_pos_iff (G T : SimpleGraph V) :
    0 < mass G T ↔ Nonempty (G ≃g T) := by
  simp only [mass, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    Int.natCast_pos, Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨⟨e, fun {x y} => he x y⟩⟩
  · rintro ⟨e⟩
    exact ⟨e.toEquiv, fun _ _ => e.map_rel_iff⟩

theorem mass_zero (G T : SimpleGraph V) (h : ¬Nonempty (G ≃g T)) : mass G T = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  exact if_neg (fun he => h ⟨⟨e, fun {x y} => he x y⟩⟩)

theorem mass_adjoint (G T : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel T.Adj] :
    ∑ i, mass (switch G i) T = ∑ i, mass G (switch T i) := by
  unfold mass
  rw [exchange]
  conv_rhs => rw [exchange]
  apply Finset.sum_congr rfl
  intro e _
  conv_rhs => rw [← Equiv.sum_comp e]
  simp only [maps_switch]

/-- The two parents are counted with their isomorphism multiplicities. -/
noncomputable def imbalance (G H T : SimpleGraph V) (z : V → Bool) : ℤ :=
  mass G (cut T z) - mass H (cut T z)

theorem imbalance_nonzero (G H : SimpleGraph V) (h : ¬Nonempty (G ≃g H)) :
    0 < imbalance G H G (fun _ => false) := by
  have hn : ¬Nonempty (H ≃g G) := fun ⟨e⟩ => h ⟨e.symm⟩
  rw [imbalance, cut_false, mass_zero H G hn, sub_zero]
  exact (mass_pos_iff G G).mpr ⟨SimpleGraph.Iso.refl⟩

theorem imbalance_complement (G H T : SimpleGraph V) (z : V → Bool) :
    imbalance G H T (invert z) = imbalance G H T z := by
  simp [imbalance, cut_invert]

/-- Isomorphism counting transfers a switched vertex across a relabeling.
A matched deck therefore gives an exact integral kernel vector. -/
theorem imbalance_kernel (G H T : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : Matched G H) (z : V → Bool) :
    ∑ i, imbalance G H T (flipBit i z) = 0 := by
  obtain ⟨σ, hσ⟩ := h
  simp only [imbalance, ← cut_switch, cut_commute, Finset.sum_sub_distrib,
    ← mass_adjoint, sub_eq_zero]
  conv_rhs => rw [← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro i _
  exact (hσ i).elim (mass_iso (cut T z))

def transform (f : (V → Bool) → ℤ) (s : Finset V) : ℤ :=
  ∑ z : V → Bool, walsh s z * f z

theorem transform_flip (f : (V → Bool) → ℤ) (s : Finset V) (i : V) :
    transform (fun z => f (flipBit i z)) s =
      (if i ∈ s then -1 else 1) * transform f s := by
  unfold transform
  conv_lhs => rw [← Equiv.sum_comp (invEquiv (flipBit i) (flip_twice i))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  change walsh s (flipBit i z) * f (flipBit i (flipBit i z)) = _
  rw [flip_twice i z, walsh_flip, mul_assoc]

theorem kernel_pure (f : (V → Bool) → ℤ) (h : ∀ z, ∑ i, f (flipBit i z) = 0)
    (s : Finset V) (hs : Fintype.card V ≠ 2 * s.card) : transform f s = 0 := by
  have he : ∑ i, transform (fun z => f (flipBit i z)) s = 0 := by
    unfold transform
    rw [exchange]
    simp [← Finset.mul_sum, h]
  simp only [transform_flip, ← Finset.sum_mul] at he
  rw [flip_sign_sum] at he
  exact (mul_eq_zero.mp he).resolve_left (by omega)

theorem imbalance_pure (G H T : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : Matched G H) (s : Finset V) (hs : Fintype.card V ≠ 2 * s.card) :
    transform (imbalance G H T) s = 0 :=
  kernel_pure _ (imbalance_kernel G H T h) s hs

#print axioms imbalance_nonzero
#print axioms imbalance_complement
#print axioms imbalance_kernel
#print axioms imbalance_pure

/-! ## A surjective projection onto a half-sized set of coordinates -/

theorem transform_at_origin (f : (V → Bool) → ℤ) :
    ∑ s, transform f s = (2:ℤ)^Fintype.card V * f (fun _ => false) := by
  unfold transform
  rw [exchange]
  simp only [← Finset.sum_mul, walsh_origin, ite_mul, zero_mul]
  simp

theorem weighted_fiber (f : (V → Bool) → ℤ) (s : Finset V) (b : V → Bool) :
    (∑ z, (∏ i ∈ s, (1 + sign (b i) * sign (z i))) * f z) =
      ∑ t ∈ s.powerset, walsh t b * transform f t := by
  simp only [Finset.prod_one_add, Finset.prod_mul_distrib, Finset.sum_mul]
  rw [exchange]
  simp only [walsh, transform, Finset.mul_sum, mul_assoc]

theorem kernel_fiber (f : (V → Bool) → ℤ) (h : ∀ z, ∑ i, f (flipBit i z) = 0)
    (s : Finset V) (hs : Fintype.card V = 2 * s.card) (b : V → Bool) :
    (∑ z, (∏ i ∈ s, (1 + sign (b i) * sign (z i))) * f z) =
      walsh s b * transform f s := by
  rw [weighted_fiber, Finset.sum_eq_single s]
  · intro t ht ne
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.mem_powerset.mp ht, ne⟩)
    rw [kernel_pure f h t (by omega), mul_zero]
  · intro han
    exact (han (Finset.mem_powerset.mpr (Finset.Subset.refl s))).elim

theorem kernel_extension (f : (V → Bool) → ℤ) (h : ∀ z, ∑ i, f (flipBit i z) = 0)
    (s : Finset V) (hs : Fintype.card V = 2 * s.card)
    (ht : transform f s ≠ 0) (b : V → Bool) :
    ∃ z, f z ≠ 0 ∧ ∀ i ∈ s, z i = b i := by
  have hw : walsh s b ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    cases b i <;> decide
  have hn := mul_ne_zero hw ht
  rw [← kernel_fiber f h s hs b] at hn
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  refine ⟨z, fun he => hz (by rw [he, mul_zero]), ?_⟩
  intro i hi
  have hp := (mul_ne_zero_iff.mp hz).1
  have he := Finset.prod_ne_zero_iff.mp hp i hi
  revert he
  cases b i <;> cases z i <;> simp [sign]

def support (f : (V → Bool) → ℤ) : Finset (V → Bool) :=
  univ.filter (fun z => f z ≠ 0)

/-- Every binary pattern on the selected coordinates occurs in the support. -/
theorem kernel_projection (f : (V → Bool) → ℤ) (h : ∀ z, ∑ i, f (flipBit i z) = 0)
    (s : Finset V) (hs : Fintype.card V = 2 * s.card) (ht : transform f s ≠ 0) :
    s.powerset ⊆ (support f).image (fun z => s.filter fun i => z i = true) := by
  intro t hm
  obtain ⟨z, hz, hres⟩ := kernel_extension f h s hs ht (fun i => decide (i ∈ t))
  apply Finset.mem_image.mpr
  refine ⟨z, by simp [support, hz], ?_⟩
  ext i
  by_cases hi : i ∈ s
  · simp [hi, hres i hi]
  · have hit : i ∉ t := fun hmem => hi (Finset.mem_powerset.mp hm hmem)
    simp [hi, hit]

theorem kernel_support (f : (V → Bool) → ℤ) (h : ∀ z, ∑ i, f (flipBit i z) = 0)
    (hzero : f (fun _ => false) ≠ 0) :
    2^(Fintype.card V / 2) ≤ (support f).card := by
  have he := mul_ne_zero (pow_ne_zero (Fintype.card V) (by decide : (2:ℤ) ≠ 0)) hzero
  rw [← transform_at_origin] at he
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have hbal : Fintype.card V = 2 * s.card := by
    by_contra hn
    exact hs (kernel_pure f h s hn)
  have hh : Fintype.card V / 2 = s.card := by omega
  rw [hh, ← Finset.card_powerset]
  exact (Finset.card_le_card (kernel_projection f h s hbal hs)).trans Finset.card_image_le

noncomputable def parentSignings (G H : SimpleGraph V) : Finset (V → Bool) :=
  univ.filter fun z => Nonempty (G ≃g cut G z) ∨ Nonempty (H ≃g cut G z)

theorem collision_support (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : Matched G H) (hneq : ¬ Nonempty (G ≃g H)) :
    2^(Fintype.card V / 2) ≤ (parentSignings G H).card := by
  apply le_trans (kernel_support _ (imbalance_kernel G H G h)
    (ne_of_gt (imbalance_nonzero G H hneq)))
  apply Finset.card_le_card
  intro z hz
  have hn := (Finset.mem_filter.mp hz).2
  refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra hno
  exact hn (by rw [imbalance, mass_zero G _ (fun he => hno (.inl he)),
    mass_zero H _ (fun he => hno (.inr he)), sub_zero])

#print axioms kernel_projection
#print axioms kernel_support
#print axioms collision_support

/-! ## Unweighted parent classes and equality of uniform moments -/

theorem mass_symm (G T : SimpleGraph V) : mass G T = mass T G := by
  unfold mass
  conv_rhs => rw [← Equiv.sum_comp (invEquiv Equiv.symm Equiv.symm_symm)]
  apply Finset.sum_congr rfl
  intro e _
  have he : mapsAdj e G T ↔ mapsAdj e.symm T G := by
    constructor
    · intro hm x y
      simpa using (hm (e.symm x) (e.symm y)).symm
    · intro hm x y
      simpa using (hm (e x) (e y)).symm
  change (if mapsAdj e G T then (1:ℤ) else 0) = if mapsAdj e.symm T G then 1 else 0
  simp only [he]

theorem mass_factor (G T : SimpleGraph V) :
    mass G T = mass G G * indicator G T := by
  rw [mass_symm G T, indicator]
  split_ifs with he
  · obtain ⟨e⟩ := he
    rw [mass_iso G e, mul_one]
  · rw [mass_zero T G he, mul_zero]

theorem weighted_moment (G H T : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : Matched G H) (s : Finset V) (hs : Fintype.card V ≠ 2 * s.card) :
    mass G G * coeff G T s = mass H H * coeff H T s := by
  have hz := imbalance_pure G H T h s hs
  simp only [transform, imbalance, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hz
  unfold coeff
  rw [Finset.mul_sum, Finset.mul_sum]
  calc
    _ = ∑ z, walsh s z * mass G (cut T z) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [mass_factor G (cut T z), mul_left_comm]
    _ = ∑ z, walsh s z * mass H (cut T z) := hz
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      rw [mass_factor H (cut T z), mul_left_comm]

noncomputable def fiber (A T : SimpleGraph V) : Finset (V → Bool) :=
  univ.filter fun z => Nonempty (cut T z ≃g A)

theorem coeff_fiber (A T : SimpleGraph V) (s : Finset V) :
    coeff A T s = ∑ z ∈ fiber A T, walsh s z := by
  simp [fiber, coeff, indicator, Finset.sum_filter]

theorem coeff_empty (A T : SimpleGraph V) :
    coeff A T ∅ = (fiber A T).card := by
  simp [coeff_fiber, walsh]

theorem weighted_total (G H T : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : Matched G H) (hn : Fintype.card V ≠ 0) :
    mass G G * (fiber G T).card = mass H H * (fiber H T).card := by
  simpa [coeff_empty] using weighted_moment G H T h ∅ (by simpa using hn)

theorem parents_in_class (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : Matched G H) (hn : Fintype.card V ≠ 0) : (fiber H G).Nonempty := by
  have hg : 0 < mass G G := (mass_pos_iff G G).mpr ⟨SimpleGraph.Iso.refl⟩
  have hm : (fun _ => false) ∈ fiber G G := by
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, cut_false]
    exact ⟨SimpleGraph.Iso.refl⟩
  have hp : 0 < ((fiber G G).card : ℤ) :=
    Int.natCast_pos.mpr (Finset.card_pos.mpr ⟨_, hm⟩)
  have he := weighted_total G H G h hn
  by_contra hno
  have hz := Finset.not_nonempty_iff_eq_empty.mp hno
  rw [hz, Finset.card_empty, Nat.cast_zero, mul_zero] at he
  exact mul_ne_zero (ne_of_gt hg) (ne_of_gt hp) he

/-- Cross multiplication expresses equality of uniform Walsh moments over
the two parent fibers without introducing fractions. -/
theorem uniform_moment (G H T : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : Matched G H) (hn : Fintype.card V ≠ 0) (s : Finset V)
    (hs : Fintype.card V ≠ 2 * s.card) :
    ((fiber H T).card : ℤ) * ∑ z ∈ fiber G T, walsh s z =
    ((fiber G T).card : ℤ) * ∑ z ∈ fiber H T, walsh s z := by
  have hg : 0 < mass G G := (mass_pos_iff G G).mpr ⟨SimpleGraph.Iso.refl⟩
  rw [← coeff_fiber, ← coeff_fiber]
  apply mul_left_cancel₀ (ne_of_gt hg)
  rw [mul_left_comm, weighted_moment G H T h s hs, ← mul_assoc,
    mul_comm _ (mass H H), ← weighted_total G H T h hn, mul_assoc]

#print axioms parents_in_class
#print axioms uniform_moment

/-- A Walsh polynomial missing the middle layer takes the same constant
on both parent fibers whenever it is constant separately on each. -/
theorem invariant_value (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : Matched G H) (hn : Fintype.card V ≠ 0)
    (c : Finset V → ℤ) (hc : ∀ s, Fintype.card V = 2 * s.card → c s = 0)
    (a b : ℤ)
    (ha : ∀ z ∈ fiber G G, ∑ s, c s * walsh s z = a)
    (hb : ∀ z ∈ fiber H G, ∑ s, c s * walsh s z = b) :
    a = b := by
  have hm : (fun _ => false) ∈ fiber G G := by
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, cut_false]
    exact ⟨SimpleGraph.Iso.refl⟩
  have hp : 0 < ((fiber G G).card : ℤ) :=
    Int.natCast_pos.mpr (Finset.card_pos.mpr ⟨_, hm⟩)
  have hq : 0 < ((fiber H G).card : ℤ) :=
    Int.natCast_pos.mpr (Finset.card_pos.mpr (parents_in_class G H h hn))
  have hsum : ((fiber H G).card : ℤ) * (∑ z ∈ fiber G G, ∑ s, c s * walsh s z) =
      ((fiber G G).card : ℤ) * (∑ z ∈ fiber H G, ∑ s, c s * walsh s z) := by
    rw [exchange]
    conv_rhs => rw [exchange]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : Fintype.card V = 2 * s.card
    · simp [hc s hs]
    · simp only [← Finset.mul_sum]
      rw [mul_left_comm _ (c s), uniform_moment G H G h hn s hs, mul_left_comm (c s)]
  rw [Finset.sum_congr rfl ha, Finset.sum_congr rfl hb, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, mul_comm _ ((fiber G G).card : ℤ)] at hsum
  exact mul_left_cancel₀ (mul_ne_zero (ne_of_gt hp) (ne_of_gt hq)) hsum

#print axioms invariant_value

#print axioms layer_eigen
#print axioms layer_inversion
#print axioms layer_equal
#print axioms collision_middle
#print axioms collision_four_dvd
#print axioms reconstruction
end Gnomon.SwitchWalsh
