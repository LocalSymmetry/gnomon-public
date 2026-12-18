import OMAStatements.S_arxiv_2601_12451
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
A numerical reduction of the cylinder conjecture for dual point-line codes.

The first input is a weight upper bound from plane words. The second counts
translations preserving the punctured vector support, ignoring its labels.
These translations form a subspace. A shear of the ambient space along that
subspace preserves support, and the minimum condition upgrades this symmetry
to exact equality of the labels. The plane section is then minimum by
counting the disjoint translates of its supported points.

Source of the conjecture: Sam Adriaensen, arXiv:2601.12451, Conjecture 1.10.
Credit: @LocalSymmetry
-/

namespace OMA.R_arxiv_2601_12451_R2
open OMA.S_arxiv_2601_12451

/-- The weight upper bound obtained by lifting any nonzero orthogonal plane word. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K : Type) [Field K] [Fintype K] [CharP K p],
    ∀ n : ℕ, 2 < n →
      let V := Fin (n + 1) → K
      let W : Submodule K V := ⊤
      ∀ f : PointIn W → ZMod p, IsMinimumWord W f →
        ∀ R plane : Submodule K V, Module.finrank K R = n - 2 →
          Module.finrank K plane = 3 → IsCompl R plane →
          ∀ g : PointIn plane → ZMod p, IsLineOrthogonal plane g →
            (∃ P, g P ≠ 0) → weight f ≤ Nat.card R * weight g

/-- A numerical lower bound on the number of periods of the lifted support. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K : Type) [Field K] [Fintype K] [CharP K p],
    ∀ n : ℕ, 2 < n →
      let V := Fin (n + 1) → K
      let W : Submodule K V := ⊤
      ∀ f : PointIn W → ZMod p, IsMinimumWord W f →
        let S : Set V := {x : V | x ≠ 0 ∧ ∃ P : PointIn W, f P ≠ 0 ∧ x ∈ P.val}
        Nat.card K ^ (n - 2) ≤ Nat.card {z : V // ∀ x ∈ S, x + z ∈ S}

/-- A word carried by a minimum support is proportional to the minimum word. -/
lemma rigid_proportional {p : ℕ} [Fact p.Prime] {K V : Type} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {W : Submodule K V} (f g : PointIn W → ZMod p)
    (hf : IsMinimumWord W f) (hg : IsLineOrthogonal W g)
    (hs : ∀ P, f P = 0 → g P = 0) (A : PointIn W) (ha : f A ≠ 0) :
    ∀ P, g P = g A / f A * f P := by
  classical
  let : Finite V := Module.finite_of_finite K
  let : Finite (Submodule K V) :=
    Finite.of_injective (fun U : Submodule K V => (U : Set V)) SetLike.coe_injective
  let : Fintype (PointIn W) := Fintype.ofFinite _
  let c := g A / f A
  let d : PointIn W → ZMod p := fun P => g P - c * f P
  have da : d A = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ ha).symm
  have hd : IsLineOrthogonal W d := by
    intro L hl hlw
    have fg := hf.1 L hl hlw
    have gg := hg L hl hlw
    rw [finsum_eq_sum_of_fintype] at fg gg ⊢
    calc
      _ = ∑ P : PointIn W, ((if P.val ≤ L then g P else 0) -
            c * (if P.val ≤ L then f P else 0)) := by
        apply Finset.sum_congr rfl
        intro P _
        by_cases h : P.val ≤ L <;> simp [h, d]
      _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, fg, gg, mul_zero, sub_zero]
  have incl : ∀ P, d P ≠ 0 → f P ≠ 0 := by
    intro P h hp
    exact h (by simp [d, hs P hp, hp])
  let j : {P // d P ≠ 0} → {P // f P ≠ 0} :=
    fun P => ⟨P.val, incl P.val P.property⟩
  have ji : Function.Injective j := by
    intro X Y h
    have hh := congrArg (fun U : {P // f P ≠ 0} => U.val) h
    exact Subtype.ext hh
  have jm : (⟨A,ha⟩ : {P // f P ≠ 0}) ∉ Set.range j := by
    rintro ⟨P, h⟩
    have eq : P.val = A := congrArg Subtype.val h
    exact P.property (eq.symm ▸ da)
  have smaller : weight d < weight f := by
    unfold weight
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_of_notMem j ji jm
  intro P
  by_contra h
  exact (Nat.not_le.mpr smaller) (hf.2.2 d hd ⟨P, sub_ne_zero.mpr h⟩)

/-- A linear symmetry preserving support and fixing one marked point fixes all values. -/
lemma minimal_rigid {p : ℕ} [Fact p.Prime] {K V : Type} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : PointIn (⊤ : Submodule K V) → ZMod p) (hf : IsMinimumWord ⊤ f)
    (e : V ≃ₗ[K] V) (t : PointIn (⊤ : Submodule K V) ≃ PointIn (⊤ : Submodule K V))
    (ht : ∀ P, (t P).val = P.val.map e.toLinearMap)
    (hs : ∀ P, f P = 0 → f (t P) = 0)
    (hfix : ∃ P, f P ≠ 0 ∧ t P = P) : ∀ P, f (t P) = f P := by
  classical
  have hg : IsLineOrthogonal ⊤ (fun P => f (t P)) := by
    intro L hl _
    have h := hf.1 (L.map e.toLinearMap) ((e.finrank_map_eq L).trans hl) le_top
    rw [← finsum_comp_equiv t] at h
    simpa only [ht, Submodule.map_le_map_iff_of_injective e.injective] using h
  obtain ⟨A, ha, hA⟩ := hfix
  intro P
  have h := rigid_proportional f (fun R => f (t R)) hf hg hs A ha P
  simpa only [hA, div_self ha, one_mul] using h

/-- Translate a lower bound for the number of periods of the punctured support
into a vertex with support constant along its fibers. -/
lemma periods_subspace {p : ℕ} {K V : Type} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : PointIn (⊤ : Submodule K V) → ZMod p)
    (k : ℕ) (hcount :
      let S : Set V := {x | x ≠ 0 ∧ ∃ P : PointIn (⊤ : Submodule K V), f P ≠ 0 ∧ x ∈ P.val}
      Nat.card K ^ k ≤ Nat.card {z : V // ∀ x ∈ S, x + z ∈ S}) :
    ∃ R : Submodule K V, Module.finrank K R = k ∧
      (∀ P : PointIn (⊤ : Submodule K V), P.val ≤ R → f P = 0) ∧
      (∀ P Q : PointIn (⊤ : Submodule K V), ¬ P.val ≤ R → ¬ Q.val ≤ R →
        R ⊔ P.val = R ⊔ Q.val → f P = 0 → f Q = 0) := by
  classical
  let S : Set V := {x | x ≠ 0 ∧ ∃ P : PointIn (⊤ : Submodule K V), f P ≠ 0 ∧ x ∈ P.val}
  have hsmul : ∀ a : K, a ≠ 0 → ∀ x ∈ S, a • x ∈ S := by
    rintro a ha x ⟨hx, P, hp, hxp⟩
    exact ⟨smul_ne_zero ha hx, P, hp, P.val.smul_mem a hxp⟩
  let D : Submodule K V :=
    { carrier := {z : V | ∀ x ∈ S, x + z ∈ S}
      zero_mem' := by
        intro x hx
        simpa only [add_zero] using hx
      add_mem' := by
        intro u v hu hv x hx
        rw [← add_assoc]
        exact hv _ (hu _ hx)
      smul_mem' := by
        intro a z hz x hx
        by_cases ha : a = 0
        · simpa only [ha, zero_smul, add_zero] using hx
        · have hm := hsmul a ha _ (hz _ (hsmul a⁻¹ (inv_ne_zero ha) _ hx))
          rwa [smul_add, smul_inv_smul₀ ha] at hm }
  have hd : Nat.card K ^ k ≤ Nat.card D := hcount
  rw [Module.natCard_eq_pow_finrank (K := K) (V := D)] at hd
  have hk : k ≤ Module.finrank K D := by
    have hK : 1 < Nat.card K := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    exact le_of_not_gt fun h => (not_lt_of_ge hd) (Nat.pow_lt_pow_right hK h)
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hk
  have hv' := hv.map' D.subtype (LinearMap.ker_eq_bot.mpr D.injective_subtype)
  let R := Submodule.span K (Set.range (D.subtype ∘ v))
  have hRD : R ≤ D := by
    apply Submodule.span_le.mpr
    rintro z ⟨i, rfl⟩
    exact (v i).property
  have hshift : ∀ z ∈ R, ∀ x ∈ S, x + z ∈ S := fun _ hz => hRD hz
  refine ⟨R, (finrank_span_eq_card hv').trans (Fintype.card_fin k), ?_, ?_⟩
  · intro P hp
    by_contra hn
    have hpb : ¬ P.val ≤ ⊥ := by
      intro hh
      have hr := P.property.1
      rw [bot_unique hh] at hr
      simp at hr
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp
      (show ¬ (P.val : Set V) ⊆ (⊥ : Submodule K V) from hpb)
    have hx0 : x ≠ 0 := fun he => hx' (he.symm ▸ (⊥ : Submodule K V).zero_mem)
    have hm := hshift (-x) (R.neg_mem (hp hx)) x ⟨hx0, P, hn, hx⟩
    exact hm.1 (add_neg_cancel x)
  · intro P Q _ hq hpq hz
    by_contra hn
    obtain ⟨y, hy, hyr⟩ := Set.not_subset.mp (show ¬ (Q.val : Set V) ⊆ R from hq)
    have hy0 : y ≠ 0 := fun he => hyr (he.symm ▸ R.zero_mem)
    have hys : y ∈ R ⊔ P.val := by rw [hpq]; exact Submodule.mem_sup_right hy
    obtain ⟨r, hr, x, hx, hsum⟩ := Submodule.mem_sup.mp hys
    have hm := hshift (-r) (R.neg_mem hr) y ⟨hy0, Q, hn, hy⟩
    have hyx : y + -r = x := by rw [← hsum, ← sub_eq_add_neg, add_sub_cancel_left]
    rw [hyx] at hm
    obtain ⟨hx0, A, ha, hxa⟩ := hm
    have hpa : P = A := by
      apply Subtype.ext
      rw [eq_span_singleton_of_mem_of_finrank_eq_one P.property.1 hx hx0,
        eq_span_singleton_of_mem_of_finrank_eq_one A.property.1 hxa hx0]
    exact ha (hpa ▸ hz)

/-- A transvection carrying one fiber point to another and fixing the auxiliary point. -/
lemma shear_exists {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (R P Q T : Submodule K V) (hp : Module.finrank K P = 1) (hq : Module.finrank K Q = 1)
    (hpR : ¬ P ≤ R) (hqR : ¬ Q ≤ R) (hpq : R ⊔ P = R ⊔ Q)
    (ht : ¬ T ≤ R ⊔ P) (ht1 : Module.finrank K T = 1) :
    ∃ e : V ≃ₗ[K] V, P.map e.toLinearMap = Q ∧ T.map e.toLinearMap = T ∧ ∀ x, e x - x ∈ R := by
  obtain ⟨x, hxP, hxR⟩ := Set.not_subset.mp (show ¬ (P : Set V) ⊆ R from hpR)
  have hx0 : x ≠ 0 := fun h => hxR (h.symm ▸ R.zero_mem)
  have hx : x ∉ R ⊔ T := by
    intro h
    obtain ⟨u, hu, t, htT, hut⟩ := Submodule.mem_sup.mp h
    have ht0 : t ≠ 0 := by
      intro he
      rw [he, add_zero] at hut
      exact hxR (hut ▸ hu)
    apply ht
    rw [eq_span_singleton_of_mem_of_finrank_eq_one ht1 htT ht0,
      Submodule.span_singleton_le_iff_mem]
    have htx : x - u = t := by rw [← hut, add_sub_cancel_left]
    rw [← htx]
    exact (R ⊔ P : Submodule K V).sub_mem (Submodule.mem_sup_right hxP)
      (Submodule.mem_sup_left hu)
  have hxQ : x ∈ R ⊔ Q := hpq ▸ (Submodule.mem_sup_right hxP : x ∈ R ⊔ P)
  obtain ⟨r, hr, y, hyQ, hry⟩ := Submodule.mem_sup.mp hxQ
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, add_zero] at hry
    have hpr : P ≤ R := by
      rw [eq_span_singleton_of_mem_of_finrank_eq_one hp hxP hx0,
        Submodule.span_singleton_le_iff_mem]
      exact hry ▸ hr
    apply hqR
    calc
      Q ≤ R ⊔ Q := le_sup_right
      _ = R ⊔ P := hpq.symm
      _ = R := sup_eq_left.mpr hpr
  obtain ⟨f, hf, hfx⟩ := LinearMap.exists_extend_of_notMem
    (0 : ↥(R ⊔ T) →ₗ[K] K) hx 1
  have hf0 : ∀ z ∈ R ⊔ T, f z = 0 := fun z hz =>
    DFunLike.congr_fun hf (⟨z, hz⟩ : ↥(R ⊔ T))
  have hfr : f r = 0 := hf0 r (Submodule.mem_sup_left hr)
  let e : V ≃ₗ[K] V :=
    { toLinearMap := LinearMap.id - f.smulRight r
      invFun := fun z => z + f z • r
      left_inv := by
        intro z
        change z - f z • r + f (z - f z • r) • r = z
        simp [hfr]
      right_inv := by
        intro z
        change z + f z • r - f (z + f z • r) • r = z
        simp [hfr] }
  have he : ∀ z, e.toLinearMap z = z - f z • r := fun _ => rfl
  have heT : ∀ z ∈ T, e.toLinearMap z = z := by
    intro z hz
    rw [he, hf0 z (Submodule.mem_sup_right hz), zero_smul, sub_zero]
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [eq_span_singleton_of_mem_of_finrank_eq_one hp hxP hx0,
        eq_span_singleton_of_mem_of_finrank_eq_one hq hyQ hy0,
        Submodule.map_span, Set.image_singleton, he, hfx, one_smul, ← hry, add_sub_cancel_left]
  · apply le_antisymm
    · rintro z ⟨w, hw, rfl⟩
      rwa [heT w hw]
    · exact fun z hz => ⟨z, hz, heT z hz⟩
  · intro z
    change z - f z • r - z ∈ R
    rw [sub_right_comm, sub_self, zero_sub]
    exact R.neg_mem (R.smul_mem _ hr)

/-- An outside direction through a marked point rules out a proper supporting subspace. -/
lemma support_spans {p : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : PointIn (⊤ : Submodule K V) → ZMod p)
    (hf : IsMinimumWord ⊤ f) (U : Submodule K V) (hu : U ≠ ⊤) :
    ∃ T : PointIn (⊤ : Submodule K V), f T ≠ 0 ∧ ¬ T.val ≤ U := by
  classical
  by_contra h
  have hsub : ∀ T, f T ≠ 0 → T.val ≤ U := fun T hn =>
    Classical.byContradiction fun hm => h ⟨T, hn, hm⟩
  obtain ⟨P, hp⟩ := hf.2.1
  have hpu := hsub P hp
  have htop : ¬ (⊤ : Submodule K V) ≤ U := fun hl => hu (top_unique hl)
  obtain ⟨x, -, hx⟩ := Set.not_subset.mp (show ¬ (↑(⊤ : Submodule K V) : Set V) ⊆ U from htop)
  have hxP : x ∉ P.val := fun hm => hx (hpu hm)
  let L := P.val ⊔ Submodule.span K {x}
  have hL : Module.finrank K L = 2 := by
    change Module.finrank K (P.val ⊔ Submodule.span K {x} : Submodule K V) = 2
    rw [Submodule.finrank_sup_span_singleton hxP, P.property.1]
  have hLP : L ⊓ U = P.val := by
    dsimp only [L]
    rw [sup_inf_assoc_of_le _ hpu, (Submodule.disjoint_span_singleton_of_notMem hx).symm.eq_bot,
      sup_bot_eq]
  have hterm : ∀ T : PointIn (⊤ : Submodule K V), T ≠ P →
      (if T.val ≤ L then f T else 0) = 0 := by
    intro T hT
    by_cases htl : T.val ≤ L
    · rw [if_pos htl]
      by_contra hn
      have hle : T.val ≤ P.val := hLP ▸ (le_inf htl (hsub T hn) : T.val ≤ L ⊓ U)
      exact hT (Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle
        (T.property.1.trans P.property.1.symm)))
    · exact if_neg htl
  have hline := hf.1 L hL le_top
  have hpl : P.val ≤ L := le_sup_left
  rw [finsum_eq_single _ P hterm, if_pos hpl] at hline
  exact hp hline

section PlaneBase
variable {p : ℕ} {K V : Type} [Field K]
    [AddCommGroup V] [Module K V]

/-- Adding a vector of the vertex space does not alter the join. -/
lemma base_shift (R : Submodule K V) (r v : V) (hr : r ∈ R) :
    R ⊔ Submodule.span K {r + v} = R ⊔ Submodule.span K {v} := by
  apply le_antisymm
  · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    exact Submodule.mem_sup.mpr ⟨r, hr, v, Submodule.mem_span_singleton_self v, rfl⟩
  · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    exact Submodule.mem_sup.mpr ⟨-r, R.neg_mem hr, r+v,
      Submodule.mem_span_singleton_self (r+v), neg_add_cancel_left r v⟩

lemma base_inter (R plane : Submodule K V) (hc : IsCompl R plane)
    (Q : PointIn plane) : (R ⊔ Q.val) ⊓ plane = Q.val := by
  rw [sup_comm R, sup_inf_assoc_of_le R Q.property.2, hc.inf_eq_bot, sup_bot_eq]

lemma base_nonzero {plane : Submodule K V} (Q : PointIn plane) :
    ∃ v : V, v ∈ Q.val ∧ v ≠ 0 := by
  apply Q.val.ne_bot_iff.mp
  intro h
  have hq := Q.property.1
  rw [h, finrank_bot] at hq
  exact Nat.zero_ne_one hq

lemma base_outside (R plane : Submodule K V) (hc : IsCompl R plane)
    (Q : PointIn plane) : ¬ Q.val ≤ R := by
  obtain ⟨v, hv, hv0⟩ := base_nonzero Q
  intro h
  exact hv0 (Submodule.disjoint_def.mp hc.disjoint _ (h hv) (Q.property.2 hv))

lemma base_point (R plane : Submodule K V) (hc : IsCompl R plane)
    (P : PointIn (⊤ : Submodule K V)) (ho : ¬P.val ≤ R) :
    ∃ Q : PointIn plane, R ⊔ P.val = R ⊔ Q.val := by
  obtain ⟨x, hx, hx0⟩ := base_nonzero P
  have hxR : x ∉ R := by
    intro hh
    apply ho
    rw [eq_span_singleton_of_mem_of_finrank_eq_one P.property.1 hx hx0]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr hh
  have htot : x ∈ R ⊔ plane := by
    rw [hc.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨r, hr, v, hv, rfl⟩ := Submodule.mem_sup.mp htot
  have hv0 : v ≠ 0 := by
    intro h
    exact hxR (by rw [h, add_zero]; exact hr)
  refine ⟨⟨Submodule.span K {v}, finrank_span_singleton hv0,
    (Submodule.span_singleton_le_iff_mem _ _).mpr hv⟩, ?_⟩
  rw [eq_span_singleton_of_mem_of_finrank_eq_one P.property.1 hx hx0]
  exact base_shift R r v hr

lemma base_translate_injective (R plane : Submodule K V) (hc : IsCompl R plane)
    (v : V) (hv : v ∈ plane) (hv0 : v ≠ 0) (r s : R)
    (heq : Submodule.span K {(r : V) + v} = Submodule.span K {(s : V) + v}) :
    r = s := by
  have hr : (r : V) + v ∈ Submodule.span K {(s : V) + v} := by
    rw [← heq]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.mp hr
  rw [smul_add] at hc'
  have he : c • v - v = (r : V) - c • (s : V) := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [add_comm _ (c • (s : V))]
    exact hc'
  have hd : c • v - v = 0 := by
    apply Submodule.disjoint_def.mp hc.disjoint
    · rw [he]
      exact R.sub_mem r.property (R.smul_mem c s.property)
    · exact plane.sub_mem (plane.smul_mem c hv) hv
  have hc1 : c = 1 := by
    have h : (c - 1) • v = 0 := by rw [sub_smul, one_smul, hd]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hv0)
  rw [hc1, one_smul, one_smul] at hc'
  exact Subtype.ext (add_right_cancel hc'.symm)

lemma base_lines (f : PointIn (⊤ : Submodule K V) → ZMod p)
    (hf : IsLineOrthogonal ⊤ f) (plane : Submodule K V)
    (i : PointIn plane → PointIn (⊤ : Submodule K V))
    (hi : ∀ P, (i P).val = P.val) :
    IsLineOrthogonal plane (fun P => f (i P)) := by
  classical
  have hinj : Function.Injective i := by
    intro P Q h
    apply Subtype.ext
    rw [← hi P, ← hi Q, h]
  intro L hL hle
  let u : PointIn (⊤ : Submodule K V) → ZMod p :=
    fun P => if P.val ≤ L then f P else 0
  have hu : ∑ᶠ P, u P = 0 := hf L hL le_top
  have hui : (Set.range i).indicator u = u := by
    funext P
    by_cases h : P ∈ Set.range i
    · exact Set.indicator_of_mem h u
    · have hn : ¬P.val ≤ L := by
        intro hPL
        let Q : PointIn plane := ⟨P.val, P.property.1, hPL.trans hle⟩
        apply h
        exact ⟨Q, Subtype.ext (hi Q)⟩
      rw [Set.indicator_of_notMem h]
      exact (if_neg hn).symm
  calc
    _ = ∑ᶠ Q : PointIn plane, u (i Q) := by
      apply finsum_congr
      intro Q
      simp only [u, hi Q]
    _ = ∑ᶠ P ∈ Set.range i, u P := (finsum_mem_range hinj).symm
    _ = 0 := by rw [finsum_mem_def, hui, hu]

lemma plane_base [Fintype K] [FiniteDimensional K V]
    (f : PointIn (⊤ : Submodule K V) → ZMod p)
    (hf : IsMinimumWord ⊤ f) (R plane : Submodule K V)
    (hc : IsCompl R plane)
    (hzero : ∀ P, P.val ≤ R → f P = 0)
    (hsame : ∀ P Q, ¬ P.val ≤ R → ¬ Q.val ≤ R → R ⊔ P.val = R ⊔ Q.val → f P = f Q)
    (hbound : ∀ g : PointIn plane → ZMod p, IsLineOrthogonal plane g →
      (∃ P, g P ≠ 0) → weight f ≤ Nat.card R * weight g) :
    ∃ g : PointIn plane → ZMod p, IsMinimumWord plane g ∧
      ∀ P : PointIn (⊤ : Submodule K V),
        (P.val ≤ R → f P = 0) ∧
        (¬ P.val ≤ R → ∃ Q : PointIn plane, Q.val = (R ⊔ P.val) ⊓ plane ∧ f P = g Q) := by
  classical
  let i : PointIn plane → PointIn (⊤ : Submodule K V) :=
    fun Q => ⟨Q.val, Q.property.1, le_top⟩
  let g : PointIn plane → ZMod p := fun Q => f (i Q)
  have fibers : ∀ P : PointIn (⊤ : Submodule K V),
      ¬P.val ≤ R → ∃ Q : PointIn plane, Q.val = (R ⊔ P.val) ⊓ plane ∧ f P = g Q := by
    intro P ho
    obtain ⟨Q, he⟩ := base_point R plane hc P ho
    exact ⟨Q, by rw [he, base_inter R plane hc Q],
      hsame P (i Q) ho (base_outside R plane hc Q) he⟩
  refine ⟨g, ?_, fun P => ⟨hzero P, fibers P⟩⟩
  refine ⟨base_lines f hf.1 plane i (fun _ => rfl), ?_, ?_⟩
  · obtain ⟨P, hP⟩ := hf.2.1
    obtain ⟨Q, _, he⟩ := fibers P (fun h => hP (hzero P h))
    exact ⟨Q, fun e => hP (he.trans e)⟩
  intro g' hline hnon
  have : Finite V := Module.finite_of_finite K
  have : Finite (Submodule K V) :=
    Finite.of_injective (fun U : Submodule K V => (U : Set V)) SetLike.coe_injective
  have hlow : Nat.card R * weight g ≤ weight f := by
    unfold weight
    rw [← Nat.card_prod]
    let U := {Q : PointIn plane // g Q ≠ 0}
    choose v hv hv0 using fun Q : U => base_nonzero Q.val
    have hvr (Q : U) : v Q ∉ R := by
      intro h
      exact hv0 Q (Submodule.disjoint_def.mp hc.disjoint _ h (Q.val.property.2 (hv Q)))
    have hout (r : R) (Q : U) : (r : V) + v Q ∉ R := by
      intro h
      exact hvr Q (by simpa using R.sub_mem h r.property)
    let J (r : R) (Q : U) : PointIn (⊤ : Submodule K V) :=
      ⟨Submodule.span K {(r : V) + v Q},
        finrank_span_singleton (fun h => hout r Q (by rw [h]; exact R.zero_mem)), le_top⟩
    have heq (r : R) (Q : U) : R ⊔ (J r Q).val = R ⊔ Q.val.val := by
      rw [eq_span_singleton_of_mem_of_finrank_eq_one Q.val.property.1 (hv Q) (hv0 Q)]
      exact base_shift R r (v Q) r.property
    have hm (r : R) (Q : U) : f (J r Q) ≠ 0 := by
      have hj : ¬ (J r Q).val ≤ R := fun h =>
        hout r Q (h (Submodule.mem_span_singleton_self _))
      exact (hsame (J r Q) (i Q.val) hj (base_outside R plane hc Q.val) (heq r Q)).trans_ne
        Q.property
    let F : R × U → {P : PointIn (⊤ : Submodule K V) // f P ≠ 0} :=
      fun a => ⟨J a.1 a.2, hm a.1 a.2⟩
    apply Nat.card_le_card_of_injective F
    rintro ⟨r, Q⟩ ⟨s, Q'⟩ h
    have hjs : (J r Q).val = (J s Q').val :=
      congrArg (fun x => x.val.val) h
    have hq : Q = Q' := by
      apply Subtype.ext
      apply Subtype.ext
      change Q.val.val = Q'.val.val
      rw [← base_inter R plane hc Q.val, ← heq r Q,
        hjs, heq s Q', base_inter R plane hc Q'.val]
    subst Q'
    have hrs := base_translate_injective R plane hc (v Q)
      (Q.val.property.2 (hv Q)) (hv0 Q) r s hjs
    rw [hrs]
  exact Nat.le_of_mul_le_mul_left (hlow.trans (hbound g' hline hnon)) Nat.card_pos

end PlaneBase

/-- The vector-space action gives a permutation of the projective points. -/
lemma rigid_permutation {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] V) :
    ∃ t : PointIn (⊤ : Submodule K V) ≃ PointIn (⊤ : Submodule K V),
      ∀ P, (t P).val = P.val.map e.toLinearMap := by
  let a : (V ≃ₗ[K] V) → PointIn (⊤ : Submodule K V) → PointIn (⊤ : Submodule K V) :=
    fun u P => ⟨P.val.map u.toLinearMap, (u.finrank_map_eq P.val).trans P.property.1, le_top⟩
  have h : ∀ (u : V ≃ₗ[K] V) (P : PointIn (⊤ : Submodule K V)), a u.symm (a u P) = P := by
    intro u P
    apply Subtype.ext
    change (P.val.map u.toLinearMap).map u.symm.toLinearMap = P.val
    exact Submodule.ext fun x => by
      rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv, LinearEquiv.symm_symm,
        LinearEquiv.symm_apply_apply]
  exact ⟨⟨a e, a e.symm, h e, h e.symm⟩, fun _ => rfl⟩

/-- A linear map inducing the identity modulo R preserves each join with R. -/
lemma rigid_join {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (R X : Submodule K V) (e : V ≃ₗ[K] V) (he : ∀ x, e x - x ∈ R) :
    R ⊔ X = R ⊔ X.map e.toLinearMap := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    intro x hx
    exact Submodule.mem_sup.mpr ⟨-(e x - x), R.neg_mem (he x), e x, ⟨x, hx, rfl⟩,
      by rw [neg_sub, sub_add_cancel]⟩
  · refine sup_le le_sup_left ?_
    rintro x ⟨y, hy, rfl⟩
    exact Submodule.mem_sup.mpr ⟨e y - y, he y, y, hy, sub_add_cancel _ _⟩

/-- In a minimum word, constancy of support on the fibers forces equality of symbols. -/
lemma rigid_values {p : ℕ} [Fact p.Prime] {K V : Type} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : PointIn (⊤ : Submodule K V) → ZMod p) (hf : IsMinimumWord ⊤ f)
    (R : Submodule K V) (hd : Module.finrank K R + 1 < Module.finrank K V)
    (hz : ∀ P : PointIn (⊤ : Submodule K V), P.val ≤ R → f P = 0)
    (hs : ∀ P Q : PointIn (⊤ : Submodule K V),
      ¬ P.val ≤ R → ¬ Q.val ≤ R → R ⊔ P.val = R ⊔ Q.val → f P = 0 → f Q = 0) :
    ∀ P Q : PointIn (⊤ : Submodule K V),
      ¬ P.val ≤ R → ¬ Q.val ≤ R → R ⊔ P.val = R ⊔ Q.val → f P = f Q := by
  intro P Q hp hq hpq
  have hu : R ⊔ P.val ≠ ⊤ := by
    intro h
    have hdim := R.finrank_sup_add_finrank_inf_eq P.val
    rw [h, finrank_top, P.property.1] at hdim
    omega
  obtain ⟨T, hT, ht⟩ := support_spans f hf (R ⊔ P.val) hu
  obtain ⟨e, heP, heT, he⟩ := shear_exists R P.val Q.val T.val P.property.1 Q.property.1
    hp hq hpq ht T.property.1
  obtain ⟨t, hmap⟩ := rigid_permutation e
  have hzero : ∀ X, f X = 0 → f (t X) = 0 := by
    intro X hx
    have hj : R ⊔ X.val = R ⊔ (t X).val := by
      rw [hmap]
      exact rigid_join R X.val e he
    by_cases h : (t X).val ≤ R
    · exact hz _ h
    · exact hs _ _ (fun hle => h (sup_eq_left.mp (hj.symm.trans (sup_eq_left.mpr hle)))) h hj hx
  have hfix : t T = T := Subtype.ext ((hmap T).trans heT)
  have hmove : t P = Q := Subtype.ext ((hmap P).trans heP)
  have h := minimal_rigid f hf e t hmap hzero ⟨T, hT, hfix⟩ P
  rw [hmove] at h
  exact h.symm

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2601_12451.main := by
  intro h1 h2 p hp K _ _ _ n hn
  let : Fact p.Prime := ⟨hp⟩
  dsimp only
  intro f hf
  obtain ⟨R, hr, hz, hs⟩ := periods_subspace f (n - 2) (h2 p hp K n hn f hf)
  obtain ⟨plane, hc⟩ := Submodule.exists_isCompl R
  have hv : Module.finrank K (Fin (n + 1) → K) = n + 1 := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hpl : Module.finrank K plane = 3 := by
    have h := Submodule.finrank_add_eq_of_isCompl hc
    rw [hv, hr] at h
    omega
  have hd : Module.finrank K R + 1 < Module.finrank K (Fin (n + 1) → K) := by
    rw [hr, hv]
    omega
  exact ⟨R, plane, hr, hpl, hc, plane_base f hf R plane hc hz (rigid_values f hf R hd hz hs)
    (h1 p hp K n hn f hf R plane hr hpl hc)⟩

end OMA.R_arxiv_2601_12451_R2
