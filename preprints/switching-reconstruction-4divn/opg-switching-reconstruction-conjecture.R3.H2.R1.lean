import OMAReductions.R_opg_switching_reconstruction_conjecture_R3

/-!
# A half-cube obstruction for switching reconstruction

Credit: @LocalSymmetry

Use the reference graph G and switch across an arbitrary bipartition z.
Give z the number of isomorphisms from G to that cut, minus the number
from H. Counting permutations moves a single switch across a relabeling.
A matched deck therefore puts this integral function in the kernel of
cube adjacency. Its Fourier coefficients vanish off the middle layer.

Every nonzero middle coefficient gives an entire half-cube of patterns
in the projection of the support. We prove that when the support has
minimal size, the projection is bijective and its signs alternate with
the projected bits, with a single absolute multiplicity. Otherwise the
question is to separate the two graph counts by a nonmiddle moment.
Neither remaining task takes equality of decks as a hypothesis.
-/

namespace OMA.R_opg_switching_reconstruction_conjecture_R3_H2_R1

open Finset SimpleGraph
open OMA.S_opg_switching_reconstruction_conjecture
open scoped Classical

/-- In the smallest case one half of the coordinates determines the entire
support and the two graph types alternate according to the parity on that
half. Rule out such an integral alternating graph count. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj],
    8 ≤ Fintype.card V → Fintype.card V % 4 = 0 →
    (∃ v, 0 < G.degree v) → (∃ v, G.degree v < Fintype.card V - 1) →
    (∃ σ : V ≃ V, ∀ v, G.degree v = H.degree (σ v)) →
    let cut := fun (z : V → Bool) => SimpleGraph.fromRel
      (fun x y => if z x = z y then G.Adj x y else ¬ G.Adj x y)
    let count := fun (A B : SimpleGraph V) =>
      ∑ e : V ≃ V, if ∀ x y, B.Adj (e x) (e y) ↔ A.Adj x y then (1:ℤ) else 0
    let f := fun z => count G (cut z) - count H (cut z)
    let P := univ.filter fun z => f z ≠ 0
    let w := fun (s : Finset V) (z : V → Bool) => ∏ i ∈ s, if z i then (-1:ℤ) else 1
    0 < f (fun _ => false) →
    (∀ z : V → Bool, ∑ i : V, f (fun v => if v = i then !(z v) else z v) = 0) →
    ∀ s : Finset V, Fintype.card V = 2 * s.card →
      s.powerset ⊆ P.image (fun z => s.filter fun i => z i = true) →
      Set.InjOn (fun z => s.filter fun i => z i = true) (P : Set (V → Bool)) →
      (∀ z ∈ P, f z = w s z * f (fun _ => false)) → False

/-- Larger supports. For two such graph types with a nonzero middle
moment, show that some other moment outside the middle distinguishes
the isomorphism counts. This task involves no switching deck. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj],
    8 ≤ Fintype.card V → Fintype.card V % 4 = 0 →
    (∃ v, 0 < G.degree v) → (∃ v, G.degree v < Fintype.card V - 1) →
    (∃ σ : V ≃ V, ∀ v, G.degree v = H.degree (σ v)) →
    let cut := fun (z : V → Bool) => SimpleGraph.fromRel
      (fun x y => if z x = z y then G.Adj x y else ¬ G.Adj x y)
    let count := fun (A B : SimpleGraph V) =>
      ∑ e : V ≃ V, if ∀ x y, B.Adj (e x) (e y) ↔ A.Adj x y then (1:ℤ) else 0
    let f := fun z => count G (cut z) - count H (cut z)
    let P := univ.filter fun z => f z ≠ 0
    let w := fun (s : Finset V) (z : V → Bool) => ∏ i ∈ s, if z i then (-1:ℤ) else 1
    let F := fun s => ∑ z : V → Bool, w s z * f z
    0 < f (fun _ => false) →
    ∀ s : Finset V, Fintype.card V = 2 * s.card → F s ≠ 0 → 2^s.card < P.card →
      s.powerset ⊆ P.image (fun z => s.filter fun i => z i = true) →
      ∃ t : Finset V, Fintype.card V ≠ 2 * t.card ∧ F t ≠ 0

variable {V : Type} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1600000 in
theorem exchange {α β : Type} (s : Finset α) (t : Finset β) (f : α → β → ℤ) :
    ∑ i ∈ s, ∑ j ∈ t, f i j = ∑ j ∈ t, ∑ i ∈ s, f i j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih, Finset.sum_add_distrib]

set_option maxHeartbeats 1600000 in
theorem deck_kernel (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : ∃ σ : V ≃ V, ∀ i, Nonempty (switch G i ≃g switch H (σ i)))
    (hne : ¬Nonempty (G ≃g H)) :
    let cut := fun (z : V → Bool) => SimpleGraph.fromRel
      (fun x y => if z x = z y then G.Adj x y else ¬ G.Adj x y)
    let count := fun (A B : SimpleGraph V) =>
      ∑ e : V ≃ V, if ∀ x y, B.Adj (e x) (e y) ↔ A.Adj x y then (1:ℤ) else 0
    let f := fun z => count G (cut z) - count H (cut z)
    0 < f (fun _ => false) ∧ ∀ z : V → Bool, ∑ i : V, f (fun v => if v = i then !(z v) else z v) = 0 := by
  let cut (A : SimpleGraph V) (z : V → Bool) : SimpleGraph V :=
    SimpleGraph.fromRel fun x y => if z x = z y then A.Adj x y else ¬A.Adj x y
  let flipBit (i : V) (z : V → Bool) : V → Bool := fun v => if v = i then !(z v) else z v
  let mapsAdj (e : V ≃ V) (A B : SimpleGraph V) : Prop :=
    ∀ x y, B.Adj (e x) (e y) ↔ A.Adj x y
  let mass (A B : SimpleGraph V) : ℤ := ∑ e : V ≃ V, if mapsAdj e A B then (1:ℤ) else 0
  let precomp (e : V ≃ V) : (V ≃ V) ≃ (V ≃ V) :=
    { toFun := fun f => e.trans f
      invFun := fun f => e.symm.trans f
      left_inv := by intro f; ext x; simp
      right_inv := by intro f; ext x; simp }
  have cut_adj (G : SimpleGraph V) (z : V → Bool) (x y : V) :
      (cut G z).Adj x y ↔ x ≠ y ∧ (if z x = z y then G.Adj x y else ¬G.Adj x y) := by
    unfold cut
    rw [SimpleGraph.fromRel_adj]
    rw [G.adj_comm y x]
    by_cases h : z x = z y
    · rw [if_pos h, if_pos h.symm, or_self]
    · rw [if_neg h, if_neg (Ne.symm h), or_self]
  have switch_adj (G : SimpleGraph V) [DecidableRel G.Adj] (i x y : V) :
      (switch G i).Adj x y ↔ x ≠ y ∧ (if x = i ∨ y = i then ¬G.Adj x y else G.Adj x y) := by
    rw [switch, SimpleGraph.fromRel_adj]
    rw [G.adj_comm y x]
    by_cases h : x = i ∨ y = i
    · rw [if_pos h, if_pos h.symm, or_self]
    · rw [if_neg h, if_neg (mt Or.symm h), or_self]
  have cut_false (G : SimpleGraph V) : cut G (fun _ => false) = G := by
    ext x y
    simp only [cut_adj, if_true]
    exact and_iff_right_of_imp (fun h => h.ne)
  have cut_switch (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (z : V → Bool) :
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
  have cut_commute (A : SimpleGraph V) [DecidableRel A.Adj] (i : V) (z : V → Bool) :
      cut (switch A i) z = switch (cut A z) i := by
    ext x y
    by_cases h : x = y
    · subst y
      simp
    by_cases g : x = i ∨ y = i <;> by_cases k : z x = z y <;>
      simp [cut_adj, switch_adj, h, g, k]
  have maps_switch (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj]
      (e : V ≃ V) (i : V) :
      mapsAdj e (switch A i) B ↔ mapsAdj e A (switch B (e i)) := by
    unfold mapsAdj
    refine forall_congr' fun x => forall_congr' fun y => ?_
    by_cases h : x = y
    · subst y
      simp
    by_cases g : x = i ∨ y = i <;> simp [switch_adj, h, g]
    by_cases ha : A.Adj x y <;> simp [ha]
  have mass_iso (T : SimpleGraph V) {G H : SimpleGraph V} (e : G ≃g H) :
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
  have diagonal (A : SimpleGraph V) : 0 < mass A A := by
    let e := Equiv.refl V
    have he : mapsAdj e A A := fun _ _ => Iff.rfl
    have bound : (if mapsAdj e A A then (1:ℤ) else 0) ≤ mass A A := by
      unfold mass
      exact Finset.single_le_sum (f := fun u : V ≃ V => if mapsAdj u A A then (1:ℤ) else 0)
        (fun u _ => by split <;> decide) (mem_univ e)
    rw [if_pos he] at bound
    omega
  have mass_zero (G T : SimpleGraph V) (h : ¬Nonempty (G ≃g T)) : mass G T = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    exact if_neg (fun he => h ⟨⟨e, fun {x y} => he x y⟩⟩)
  have mass_adjoint (G T : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel T.Adj] :
      ∑ i, mass (switch G i) T = ∑ i, mass G (switch T i) := by
    unfold mass
    rw [exchange]
    conv_rhs => rw [exchange]
    apply Finset.sum_congr rfl
    intro e _
    conv_rhs => rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : mapsAdj e (switch G i) T
    · rw [if_pos he, if_pos ((maps_switch G T e i).mp he)]
    · rw [if_neg he, if_neg (mt (maps_switch G T e i).mpr he)]
  change 0 < mass G (cut G (fun _ => false)) - mass H (cut G (fun _ => false)) ∧
    ∀ z, ∑ i, (mass G (cut G (flipBit i z)) - mass H (cut G (flipBit i z))) = 0
  constructor
  · have hn : ¬Nonempty (H ≃g G) := fun ⟨e⟩ => hne ⟨e.symm⟩
    rw [cut_false, mass_zero H G hn, sub_zero]
    exact diagonal G
  intro z
  obtain ⟨σ, hσ⟩ := h
  simp only [← cut_switch, cut_commute, Finset.sum_sub_distrib, ← mass_adjoint, sub_eq_zero]
  conv_rhs => rw [← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro i _
  exact (hσ i).elim (mass_iso (cut G z))

set_option maxHeartbeats 1600000 in
theorem profile (f : (V → Bool) → ℤ)
    (h : ∀ z : V → Bool, ∑ i : V, f (fun v => if v = i then !(z v) else z v) = 0)
    (hp : 0 < f (fun _ => false)) :
    let P := univ.filter fun z => f z ≠ 0
    let w := fun (s : Finset V) (z : V → Bool) => ∏ i ∈ s, if z i then (-1:ℤ) else 1
    let F := fun s => ∑ z : V → Bool, w s z * f z
    (∀ t : Finset V, Fintype.card V ≠ 2 * t.card → F t = 0) ∧
    (∃ s : Finset V, Fintype.card V = 2 * s.card ∧ F s ≠ 0 ∧
      s.powerset ⊆ P.image (fun z => s.filter fun i => z i = true) ∧
      ∀ b : V → Bool, ∑ z : V → Bool, (∏ i ∈ s, (1 + (if b i then (-1:ℤ) else 1) *
       (if z i then (-1:ℤ) else 1))) * f z = w s b * F s) := by
  let flipBit (i : V) (z : V → Bool) : V → Bool := fun v => if v = i then !(z v) else z v
  let sign (b : Bool) : ℤ := if b then -1 else 1
  let walsh (s : Finset V) (z : V → Bool) : ℤ := ∏ i ∈ s, sign (z i)
  let transform (u : (V → Bool) → ℤ) (s : Finset V) := ∑ z, walsh s z * u z
  let support (u : (V → Bool) → ℤ) := univ.filter (fun z => u z ≠ 0)
  let invEquiv (g : (V → Bool) → (V → Bool)) (hg : Function.Involutive g) :
      (V → Bool) ≃ (V → Bool) := ⟨g,g,hg,hg⟩
  have flip_twice (i : V) : Function.Involutive (flipBit i) := by
    intro z
    funext v
    by_cases h : v = i <;> simp [flipBit, h]
  have sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]
  have walsh_flip (s : Finset V) (i : V) (z : V → Bool) :
      walsh s (flipBit i z) = (if i ∈ s then -1 else 1) * walsh s z := by
    have p (j : V) : sign (flipBit i z j) = (if j = i then -1 else 1) * sign (z j) := by
      by_cases hj : j = i <;> simp [flipBit, hj, sign_not]
    simp only [walsh, p, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  have walsh_origin (z : V → Bool) :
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
  have flip_sign_sum (s : Finset V) :
      (∑ i : V, if i ∈ s then (-1:ℤ) else 1) = (Fintype.card V : ℤ) - 2 * s.card := by
    have e (i : V) : (if i ∈ s then (-1:ℤ) else 1) = 1 - 2 * (if i ∈ s then 1 else 0) := by
      split <;> decide
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
    simp
  have transform_flip (f : (V → Bool) → ℤ) (s : Finset V) (i : V) :
      transform (fun z => f (flipBit i z)) s =
        (if i ∈ s then -1 else 1) * transform f s := by
    unfold transform
    conv_lhs => rw [← Equiv.sum_comp (invEquiv (flipBit i) (flip_twice i))]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    change walsh s (flipBit i z) * f (flipBit i (flipBit i z)) = _
    rw [flip_twice i z, walsh_flip, mul_assoc]
  have kernel_pure (f : (V → Bool) → ℤ) (h : ∀ z, ∑ i, f (flipBit i z) = 0)
      (s : Finset V) (hs : Fintype.card V ≠ 2 * s.card) : transform f s = 0 := by
    have he : ∑ i, transform (fun z => f (flipBit i z)) s = 0 := by
      unfold transform
      rw [exchange]
      simp [← Finset.mul_sum, h]
    simp only [transform_flip, ← Finset.sum_mul] at he
    rw [flip_sign_sum] at he
    exact (mul_eq_zero.mp he).resolve_left (by omega)
  have transform_at_origin (f : (V → Bool) → ℤ) :
      ∑ s, transform f s = (2:ℤ)^Fintype.card V * f (fun _ => false) := by
    unfold transform
    rw [exchange]
    simp only [← Finset.sum_mul, walsh_origin, ite_mul, zero_mul]
    simp
  have weighted_fiber (f : (V → Bool) → ℤ) (s : Finset V) (b : V → Bool) :
      (∑ z, (∏ i ∈ s, (1 + sign (b i) * sign (z i))) * f z) =
        ∑ t ∈ s.powerset, walsh t b * transform f t := by
    simp only [Finset.prod_one_add, Finset.prod_mul_distrib, Finset.sum_mul]
    rw [exchange]
    simp only [walsh, transform, Finset.mul_sum, mul_assoc]
  have kernel_fiber (f : (V → Bool) → ℤ) (h : ∀ z, ∑ i, f (flipBit i z) = 0)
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
  have kernel_extension (f : (V → Bool) → ℤ) (h : ∀ z, ∑ i, f (flipBit i z) = 0)
      (s : Finset V) (hs : Fintype.card V = 2 * s.card)
      (ht : transform f s ≠ 0) (b : V → Bool) :
      ∃ z, f z ≠ 0 ∧ ∀ i ∈ s, z i = b i := by
    have hw : walsh s b ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      cases b i <;> simp [sign]
    have hn := mul_ne_zero hw ht
    rw [← kernel_fiber f h s hs b] at hn
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    refine ⟨z, fun he => hz (by rw [he, mul_zero]), ?_⟩
    intro i hi
    have hp := (mul_ne_zero_iff.mp hz).1
    have he := Finset.prod_ne_zero_iff.mp hp i hi
    revert he
    cases b i <;> cases z i <;> simp [sign]
  have kernel_projection (f : (V → Bool) → ℤ) (h : ∀ z, ∑ i, f (flipBit i z) = 0)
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
  have he := mul_ne_zero (pow_ne_zero (Fintype.card V) (by decide : (2:ℤ) ≠ 0)) (ne_of_gt hp)
  rw [← transform_at_origin f] at he
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have hbal : Fintype.card V = 2 * s.card := by
    by_contra hn
    exact hs (kernel_pure f h s hn)
  exact ⟨kernel_pure f h, s, hbal, hs, kernel_projection f h s hbal hs, kernel_fiber f h s hbal⟩

set_option maxHeartbeats 1600000 in
theorem alternating (f : (V → Bool) → ℤ) (hp : 0 < f (fun _ => false))
    (s : Finset V)
    (hinj : Set.InjOn (fun z : V → Bool => s.filter fun i => z i = true)
      (↑(univ.filter fun z => f z ≠ 0) : Set (V → Bool))) :
    let w := fun (z : V → Bool) => ∏ i ∈ s, if z i then (-1:ℤ) else 1
    let F := ∑ z : V → Bool, w z * f z
    (∀ b : V → Bool, ∑ z : V → Bool, (∏ i ∈ s, (1 + (if b i then (-1:ℤ) else 1) *
       (if z i then (-1:ℤ) else 1))) * f z = w b * F) →
    ∀ z ∈ univ.filter (fun y => f y ≠ 0), f z = w z * f (fun _ => false) := by
  intro w F h
  have he (z : V → Bool) (hz : z ∈ univ.filter (fun y => f y ≠ 0)) :
      (2:ℤ)^s.card * f z = w z * F := by
    rw [← h z, Finset.sum_eq_single z]
    · have hsq (i : V) :
          1 + (if z i then (-1:ℤ) else 1) * (if z i then (-1:ℤ) else 1) = 2 := by
        cases z i <;> decide
      simp only [hsq, Finset.prod_const]
    · intro y _ hyz
      by_cases hy : f y = 0
      · rw [hy, mul_zero]
      apply mul_eq_zero_of_left
      by_contra ha
      have hmatch (i : V) (hi : i ∈ s) : y i = z i := by
        have hm := Finset.prod_ne_zero_iff.mp ha i hi
        revert hm
        cases y i <;> cases z i <;> simp
      apply hyz
      refine hinj (Finset.mem_filter.mpr ⟨mem_univ _,hy⟩) hz ?_
      exact Finset.filter_congr fun i hi => by rw [hmatch i hi]
    · simp
  have he0 := he (fun _ => false) (Finset.mem_filter.mpr ⟨mem_univ _,ne_of_gt hp⟩)
  have hw0 : w (fun _ => false) = 1 := by simp [w]
  rw [hw0, one_mul] at he0
  intro z hz
  apply mul_left_cancel₀ (pow_ne_zero s.card (by decide : (2:ℤ) ≠ 0))
  rw [he z hz, mul_left_comm ((2:ℤ)^s.card), he0]

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_opg_switching_reconstruction_conjecture_R3.H2 := by
  intro hsmall hlarge V _ _ G H _ _ hn h4 hpos hlt hdeck
  obtain ⟨σ, hd, hc⟩ := hdeck
  by_contra hne
  let cut := fun (z : V → Bool) => SimpleGraph.fromRel
    (fun x y => if z x = z y then G.Adj x y else ¬ G.Adj x y)
  let count := fun (A B : SimpleGraph V) =>
    ∑ e : V ≃ V, if ∀ x y, B.Adj (e x) (e y) ↔ A.Adj x y then (1:ℤ) else 0
  let f := fun z => count G (cut z) - count H (cut z)
  let P := univ.filter fun z => f z ≠ 0
  obtain ⟨hp,hk⟩ := deck_kernel G H ⟨σ,hc⟩ hne
  obtain ⟨hm,s,hs,hF,hproj,hfiber⟩ := profile f hk hp
  have hb : 2^s.card ≤ (P.image (fun z => s.filter fun i => z i = true)).card := by
    rw [← Finset.card_powerset]
    exact Finset.card_le_card hproj
  by_cases hbig : 2^s.card < P.card
  · obtain ⟨t, ht, hne_t⟩ := hlarge V G H hn h4 hpos hlt ⟨σ,hd⟩ hp s hs hF hbig hproj
    exact hne_t (hm t ht)
  have hi : Set.InjOn (fun z => s.filter fun i => z i = true) (P : Set (V → Bool)) :=
    Finset.card_image_iff.mp (le_antisymm Finset.card_image_le ((not_lt.mp hbig).trans hb))
  exact hsmall V G H hn h4 hpos hlt ⟨σ,hd⟩ hp hk s hs hproj hi
    (alternating f hp s hi hfiber)

end OMA.R_opg_switching_reconstruction_conjecture_R3_H2_R1
