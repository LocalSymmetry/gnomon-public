import OMAReductions.R_arxiv_2601_12451_R2
import Mathlib.LinearAlgebra.Projection
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_arxiv_2601_12451
open OMA.R_arxiv_2601_12451_R2
open scoped Classical

namespace UpperCylinder

variable {p : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Nonzero vectors determine their point. -/
lemma point_unique {W : Submodule K V} {P Q : PointIn W} {x : V}
    (hx : x ≠ 0) (hp : x ∈ P.val) (hq : x ∈ Q.val) : P = Q := by
  apply Subtype.ext
  rw [eq_span_singleton_of_mem_of_finrank_eq_one P.property.1 hp hx,
    eq_span_singleton_of_mem_of_finrank_eq_one Q.property.1 hq hx]

/-- Each marked point in L contributes exactly one punctured one-space. -/
lemma vector_sum [Fintype K] [FiniteDimensional K V] {M : Type} [AddCommMonoid M] {W : Submodule K V}
    (g : PointIn W → M) (F : V → M) (hzero : F 0 = 0)
    (hval : ∀ (P : PointIn W) (x : V), x ≠ 0 → x ∈ P.val → F x = g P)
    (L : Submodule K V) (hl : L ≤ W) :
    (∑ᶠ x : L, F x) =
      (Nat.card K - 1) • ∑ᶠ P : PointIn W, if P.val ≤ L then g P else 0 := by
  let : Finite V := Module.finite_of_finite K
  let : Finite (Submodule K V) :=
    Finite.of_injective (fun U : Submodule K V => (U : Set V)) SetLike.coe_injective
  let : Fintype (PointIn W) := Fintype.ofFinite _
  let : Fintype L := Fintype.ofFinite _
  let A : L → PointIn W → M := fun x P => if (x : V) ≠ 0 ∧ (x : V) ∈ P.val then g P else 0
  have row (x : L) : F x = ∑ P, A x P := by
    by_cases hx : (x : V) = 0
    · rw [hx, hzero]
      symm
      exact Finset.sum_eq_zero fun _ _ => if_neg fun h => h.1 hx
    let P : PointIn W := ⟨Submodule.span K {(x : V)}, finrank_span_singleton hx,
      (Submodule.span_singleton_le_iff_mem _ _).mpr (hl x.property)⟩
    have hxP : (x : V) ∈ P.val := Submodule.mem_span_singleton_self _
    rw [hval P x hx hxP, Finset.sum_eq_single P]
    · symm
      exact if_pos ⟨hx, hxP⟩
    · intro Q _ hq
      exact if_neg fun h => hq (point_unique hx h.2 hxP)
    · simp
  have col (P : PointIn W) :
      (∑ x, A x P) = (Nat.card K - 1) • (if P.val ≤ L then g P else 0) := by
    by_cases hp : P.val ≤ L
    · rw [if_pos hp]
      let : Fintype P.val := Fintype.ofFinite _
      have hn : Fintype.card P.val = Nat.card K := by
        rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K),
          P.property.1, pow_one]
      calc
        _ = ∑ y : P.val, if y ≠ 0 then g P else 0 := by
          symm
          refine Fintype.sum_of_injective (Submodule.inclusion hp)
            (Submodule.inclusion_injective hp) _ _ ?_ ?_
          · intro x h
            exact if_neg (fun hx => h ⟨⟨x.val, hx.2⟩, Subtype.ext rfl⟩)
          · intro y
            have hm : ((Submodule.inclusion hp y : L) : V) ∈ P.val := y.property
            have he : (((Submodule.inclusion hp y : L) : V) ≠ 0) ↔ y ≠ 0 :=
              not_congr ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
            simp only [A, hm, and_true, he]
        _ = ∑ _y ∈ Finset.univ.erase (0 : P.val), g P := by
          rw [← Finset.sum_filter]
          have aux : Finset.univ.filter (fun y : P.val => y ≠ 0) = Finset.univ.erase 0 := by
            ext
            simp
          rw [aux]
        _ = _ := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, hn]
    · rw [if_neg hp, smul_zero]
      apply Finset.sum_eq_zero
      intro x _
      refine if_neg (fun hx => hp ?_)
      rw [eq_span_singleton_of_mem_of_finrank_eq_one P.property.1 hx.2 hx.1,
        Submodule.span_singleton_le_iff_mem]
      exact x.property
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.smul_sum]
  calc
    _ = ∑ x : L, ∑ P, A x P := Finset.sum_congr rfl (fun x _ => row x)
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun P _ => col P)

/-- The homogeneous support cardinality equals the number of marked points times q minus one. -/
lemma vector_weight [Fintype K] [FiniteDimensional K V] {W : Submodule K V}
    (g : PointIn W → ZMod p) (F : V → ZMod p) (hzero : F 0 = 0)
    (hval : ∀ (P : PointIn W) (x : V), x ≠ 0 → x ∈ P.val → F x = g P) :
    (∑ᶠ x : W, if F x ≠ 0 then (1 : ℕ) else 0) = (Nat.card K - 1) * weight g := by
  let : Finite V := Module.finite_of_finite K
  let : Finite (Submodule K V) :=
    Finite.of_injective (fun U : Submodule K V => (U : Set V)) SetLike.coe_injective
  let : Fintype (PointIn W) := Fintype.ofFinite _
  have h := vector_sum (fun P : PointIn W => if g P ≠ 0 then (1 : ℕ) else 0)
    (fun x => if F x ≠ 0 then (1 : ℕ) else 0) (by simp [hzero])
    (fun P x hx hp => by rw [hval P x hx hp]) W le_rfl
  rw [h]
  rw [smul_eq_mul, finsum_eq_sum_of_fintype]
  congr 1
  unfold weight
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro P _
  exact if_pos P.property.2

lemma field_size_zero [Fintype K] [CharP K p] : (Nat.card K : ZMod p) = 0 := by
  obtain ⟨m, _, hm⟩ := FiniteField.card K p
  rw [Nat.card_eq_fintype_card, hm, Nat.cast_pow, ZMod.natCast_self, zero_pow m.ne_zero]

/-- Orthogonality on projective lines is equivalent to the homogeneous vector sums. -/
lemma vector_lines [Fintype K] [FiniteDimensional K V] [CharP K p] {W : Submodule K V}
    (g : PointIn W → ZMod p) (F : V → ZMod p) (hzero : F 0 = 0)
    (hval : ∀ (P : PointIn W) (x : V), x ≠ 0 → x ∈ P.val → F x = g P) :
    IsLineOrthogonal W g ↔
        ∀ L : Submodule K V, Module.finrank K L = 2 → L ≤ W → (∑ᶠ x : L, F x) = 0 := by
  constructor
  · intro h L hl hlw
    rw [vector_sum g F hzero hval L hlw, h L hl hlw, smul_zero]
  · intro h L hl hlw
    have hx := h L hl hlw
    rw [vector_sum g F hzero hval L hlw, nsmul_eq_mul, Nat.cast_sub Nat.card_pos,
      field_size_zero (K := K) (p := p), Nat.cast_one, zero_sub, neg_one_mul, neg_eq_zero] at hx
    exact hx

/-- On a direct sum, any function insensitive to the first summand sums with its cardinality. -/
lemma sum_along [Fintype K] [FiniteDimensional K V] {M : Type} [AddCommMonoid M]
    (U W : Submodule K V) (hc : IsCompl U W) (F : V → M)
    (hh : ∀ u : U, ∀ w : W, F ((u : V) + (w : V)) = F w) :
    (∑ᶠ x : V, F x) = Nat.card U • (∑ᶠ w : W, F w) := by
  let : Finite V := Module.finite_of_finite K
  let : Fintype U := Fintype.ofFinite _
  let : Fintype W := Fintype.ofFinite _
  rw [← finsum_comp_equiv (U.prodEquivOfIsCompl W hc).toEquiv,
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type, finsum_eq_sum_of_fintype]
  simp only [LinearEquiv.coe_toEquiv, Submodule.coe_prodEquivOfIsCompl', hh,
    Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

/-- A projective point contains a nonzero vector. -/
lemma pick_vector {W : Submodule K V} (P : PointIn W) :
    ∃ x : V, x ≠ 0 ∧ x ∈ P.val := by
  by_contra h
  have hb : P.val = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro x hx
    have hx0 : x = 0 := by
      by_contra hne
      exact h ⟨x, hne, hx⟩
    rw [hx0]
    exact Submodule.zero_mem ⊥
  have hd := P.property.1
  rw [hb, finrank_bot] at hd
  exact Nat.zero_ne_one hd

/-- Extend a projective word to vectors, setting the value at zero
    and outside its supporting submodule to zero. -/
lemma vector_extension {W : Submodule K V}
    (g : PointIn W → ZMod p) :
    ∃ G : V → ZMod p, G 0 = 0 ∧
      ∀ (P : PointIn W) (x : V), x ≠ 0 → x ∈ P.val → G x = g P := by
  let G : V → ZMod p := fun x =>
    if h : x ≠ 0 ∧ x ∈ W then
      g ⟨Submodule.span K {x}, finrank_span_singleton h.1,
        (Submodule.span_singleton_le_iff_mem _ _).mpr h.2⟩
    else 0
  refine ⟨G, ?_, ?_⟩
  · simp [G]
  · intro P x hx hxP
    have h : x ≠ 0 ∧ x ∈ W := ⟨hx, P.property.2 hxP⟩
    simp only [G, dif_pos h]
    apply congrArg g
    exact point_unique hx (Submodule.mem_span_singleton_self _) hxP

/-- The projection associated to a complementary pair, viewed as
    an ambient linear endomorphism. -/
lemma complement_projection (R plane : Submodule K V)
    (hc : IsCompl R plane) :
    ∃ π : V →ₗ[K] V,
      (∀ x, π x ∈ plane) ∧
      (∀ u : R, ∀ y : plane,
        π ((u : V) + (y : V)) = (y : V)) ∧
      (∀ y : plane, π y = (y : V)) := by
  let e : (R × plane) ≃ₗ[K] V :=
    R.prodEquivOfIsCompl plane hc
  let π : V →ₗ[K] V :=
    plane.subtype.comp
      ((LinearMap.snd K R plane).comp e.symm.toLinearMap)
  have hadd (u : R) (y : plane) :
      π ((u : V) + (y : V)) = (y : V) := by
    change ((e.symm (e (u, y))).2 : V) = (y : V)
    rw [e.symm_apply_apply]
  refine ⟨π, fun x => (e.symm x).2.property, hadd, ?_⟩
  intro y
  simpa using hadd 0 y

/-- Pulling a homogeneous plane-vector function through a linear
    projection gives a well-defined word on ambient points. -/
lemma descend_projection {plane : Submodule K V}
    (π : V →ₗ[K] V) (hπ : ∀ x, π x ∈ plane)
    (g : PointIn plane → ZMod p) (G : V → ZMod p)
    (hval : ∀ (P : PointIn plane) (x : V),
      x ≠ 0 → x ∈ P.val → G x = g P) :
    ∃ w : PointIn (⊤ : Submodule K V) → ZMod p,
      ∀ (P : PointIn (⊤ : Submodule K V)) (x : V),
        x ≠ 0 → x ∈ P.val → G (π x) = w P := by
  let W : Submodule K V := ⊤
  let r (P : PointIn W) : V :=
    Classical.choose (pick_vector P)
  have hr (P : PointIn W) : r P ≠ 0 ∧ r P ∈ P.val :=
    Classical.choose_spec (pick_vector P)
  refine ⟨fun P => G (π (r P)), ?_⟩
  intro P x hx hxP
  change G (π x) = G (π (r P))
  have hrP := hr P
  rw [eq_span_singleton_of_mem_of_finrank_eq_one
    P.property.1 hrP.2 hrP.1] at hxP
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxP
  have ha : a ≠ 0 := by
    intro h
    apply hx
    rw [h, zero_smul]
  rw [map_smul]
  by_cases hz : π (r P) = 0
  · rw [hz, smul_zero]
  let Q : PointIn plane :=
    ⟨Submodule.span K {π (r P)}, finrank_span_singleton hz,
      (Submodule.span_singleton_le_iff_mem _ _).mpr (hπ _)⟩
  have hy : π (r P) ∈ Q.val :=
    Submodule.mem_span_singleton_self _
  exact
    (hval Q (a • π (r P)) (smul_ne_zero ha hz)
      (Q.val.smul_mem a hy)).trans
      (hval Q (π (r P)) hz hy).symm

/-- A projected vector function sums to zero on each two-space.

    If the projection on the two-space has a nonzero kernel, split
    off a one-space in that kernel. Otherwise transport the sum to
    the two-dimensional image using the induced linear equivalence. -/
lemma projection_line_sum [Fintype K] [FiniteDimensional K V]
    [CharP K p] {plane : Submodule K V}
    (π : V →ₗ[K] V) (hπ : ∀ x, π x ∈ plane)
    (G : V → ZMod p)
    (hG : ∀ A : Submodule K V, Module.finrank K A = 2 →
      A ≤ plane → (∑ᶠ x : A, G x) = 0)
    (L : Submodule K V) (hL : Module.finrank K L = 2) :
    (∑ᶠ x : L, G (π x)) = 0 := by
  let T : L →ₗ[K] V := π.comp L.subtype
  change (∑ᶠ x : L, G (T x)) = 0
  by_cases h : ∃ x : L, x ≠ 0 ∧ T x = 0
  · obtain ⟨x, hx, hTx⟩ := h
    let U : Submodule K L := Submodule.span K {x}
    have hU : U ≤ LinearMap.ker T :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr
        (LinearMap.mem_ker.mpr hTx)
    obtain ⟨D, hD⟩ : ∃ D : Submodule K L, IsCompl U D := exists_isCompl U
    have hi (u : U) (v : D) :
        G (T ((u : L) + (v : L))) = G (T v) := by
      have hu : T (u : L) = 0 :=
        LinearMap.mem_ker.mp (hU u.property)
      rw [map_add, hu, zero_add]
    have hu1 : Module.finrank K U = 1 :=
      finrank_span_singleton hx
    have hcard : Nat.card U = Nat.card K := by
      rw [Module.natCard_eq_pow_finrank (K := K),
        hu1, pow_one]
    rw [sum_along U D hD (fun y : L => G (T y)) hi,
      hcard, nsmul_eq_mul,
      field_size_zero (K := K) (p := p), zero_mul]
  · have hinj : Function.Injective T := by
      intro x y hxy
      by_contra hne
      exact h ⟨x - y, sub_ne_zero.mpr hne,
        by rw [map_sub, hxy, sub_self]⟩
    let e : L ≃ₗ[K] LinearMap.range T :=
      LinearEquiv.ofInjective T hinj
    have hrank : Module.finrank K (LinearMap.range T) = 2 :=
      e.finrank_eq.symm.trans hL
    have hle : LinearMap.range T ≤ plane := by
      intro y hy
      obtain ⟨x, rfl⟩ := hy
      exact hπ (x : V)
    have himage := hG (LinearMap.range T) hrank hle
    rw [← finsum_comp_equiv e.toEquiv] at himage
    exact himage

/-- The ambient cylinder over a nonzero orthogonal plane word.

    Neither numerical dimension assumption is necessary here:
    complementarity alone supplies the requisite projection. -/
lemma lift_word [Fintype K] [FiniteDimensional K V] [CharP K p]
    (R plane : Submodule K V) (hc : IsCompl R plane)
    (g : PointIn plane → ZMod p)
    (hg : IsLineOrthogonal plane g)
    (hne : ∃ P, g P ≠ 0) :
    ∃ w : PointIn (⊤ : Submodule K V) → ZMod p,
      IsLineOrthogonal (⊤ : Submodule K V) w ∧
      (∃ P, w P ≠ 0) ∧
      weight w = Nat.card R * weight g := by
  obtain ⟨G, hG0, hGval⟩ := vector_extension g
  obtain ⟨π, hπ, hadd, hfix⟩ :=
    complement_projection R plane hc
  obtain ⟨w, hwval⟩ :=
    descend_projection π hπ g G hGval
  have hF0 : G (π 0) = 0 := by
    rw [map_zero, hG0]
  have hlines := (vector_lines g G hG0 hGval).1 hg
  have horth : IsLineOrthogonal (⊤ : Submodule K V) w := by
    apply (vector_lines w (fun x => G (π x)) hF0 hwval).2
    intro L hL _
    exact projection_line_sum π hπ G hlines L hL
  have hwne : ∃ P, w P ≠ 0 := by
    obtain ⟨P, hP⟩ := hne
    obtain ⟨x, hx, hxP⟩ := pick_vector P
    let Q : PointIn (⊤ : Submodule K V) :=
      ⟨P.val, P.property.1, le_top⟩
    have hpx : π x = x :=
      hfix ⟨x, P.property.2 hxP⟩
    refine ⟨Q, ?_⟩
    rw [← hwval Q x hx hxP, hpx, hGval P x hx hxP]
    exact hP
  refine ⟨w, horth, hwne, ?_⟩
  let etop : V ≃ (⊤ : Submodule K V) :=
    { toFun := fun x => ⟨x, by simp⟩
      invFun := fun x => x.val
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  have ht :=
    vector_weight w (fun x => G (π x)) hF0 hwval
  rw [← finsum_comp_equiv etop] at ht
  have hs :=
    sum_along R plane hc
      (fun x => if G (π x) ≠ 0 then (1 : ℕ) else 0)
      (by
        intro u y
        simp only [hadd, hfix])
  simp only [hfix] at hs
  rw [vector_weight g G hG0 hGval, smul_eq_mul] at hs
  have hq : 0 < Nat.card K - 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.sub_pos_of_lt Fintype.one_lt_card
  apply Nat.eq_of_mul_eq_mul_left hq
  exact ht.symm.trans (hs.trans (mul_left_comm _ _ _))

end UpperCylinder

/-- Plane words lift along a complementary vertex, giving the
    numerical upper bound required in reduction R2. -/
theorem OMA.solution : H1 := by
  unfold H1
  intro p hp K _K _F _C n _hn
  let : Fact p.Prime := ⟨hp⟩
  refine fun f hf R plane _ _ hc g hg hne => ?_
  obtain ⟨w, hw, hwn, hweight⟩ :=
    UpperCylinder.lift_word R plane hc g hg hne
  rw [← hweight]
  exact hf.2.2 w hw hwn

#print axioms UpperCylinder.lift_word
#print axioms OMA.solution
