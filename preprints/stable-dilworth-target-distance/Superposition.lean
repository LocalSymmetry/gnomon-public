import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

open Module Finset BigOperators Matrix

noncomputable section

namespace Gnomon
namespace Superposition

/-!
# Superposition.lean — Sequel to Budget.lean

Machine-verified Lean 4.33.0 formalization of three structural theorems for iWSP:

1. **Constrained-Polymatroid Erasure Budget Necessity & Fractional Packing Dual**
   (`polymatroid_erasure_necessity`, `polymatroid_dual_cert`) plus exact certificates
   for the 5-family `bank.json` subspaces (`30`, `34`, `44`) and the non-uncrossing
   fractional-gap instance (`k = 3, b = 3, s = 4 ⇒ m* ≥ 8`, whereas every integral
   disjoint packing gives at most `7`).
2. **Gale–CS Submatrix Conditioning Duality** (`gale_submatrix_identity`,
   `gale_spectral_correspondence`, `gale_sigma_min_eq`).
3. **Boolean Ball-Sparsity, `r = 2` Catalecticant Determinant & Additive-Coherence
   Uncertainty Law** (`ball_sparsity_lower_bound`, `two_mode_hankel_det`,
   `additive_coherence_uncertainty`, `additive_coherence_uncertainty_div`).
-/

/-! ============================================================================
## Part 1: Constrained-Polymatroid Erasure Budget & Fractional Packing Dual
============================================================================ -/

section Polymatroid

variable {K : Type*} [Field K]

/-- Collective private dimension of family subset `J`:
the codimension of the sum of all complementary subspaces `⨆ j ∉ J, U j`. -/
def privDim {k b : ℕ} (U : Fin b → Submodule K (Fin k → K)) (J : Finset (Fin b)) : ℕ :=
  k - finrank K (⨆ (j : Fin b) (_ : j ∉ J), U j : Submodule K (Fin k → K))

/-- A row family `rows j : Fin (r j) → (Fin k → K)` with rows drawn from `U j`
is `s`-erasure-resilient if deleting any at most `s` rows leaves full row span `⊤`. -/
def ErasureResilient {k b : ℕ} (r : Fin b → ℕ)
    (rows : ∀ j : Fin b, Fin (r j) → (Fin k → K)) (s : ℕ) : Prop :=
  ∀ E : Finset (Σ j : Fin b, Fin (r j)), E.card ≤ s →
    Submodule.span K { v : Fin k → K | ∃ e : Σ j : Fin b, Fin (r j), e ∉ E ∧ rows e.1 e.2 = v } = ⊤

/-- Evaluation linear map for surviving rows outside `E`. -/
def survEval {k b : ℕ} (r : Fin b → ℕ)
    (rows : ∀ j : Fin b, Fin (r j) → (Fin k → K))
    (E : Finset (Σ j : Fin b, Fin (r j))) :
    (Fin k → K) →ₗ[K] ({ e : Σ j : Fin b, Fin (r j) // e ∉ E } → K) where
  toFun x e := ∑ i : Fin k, rows e.1.1 e.1.2 i * x i
  map_add' x y := by
    funext e
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext e
    simp [Finset.mul_sum, mul_left_comm]

/-- A finite-dimensional vector space's span equals `⊤` iff the linear dot-product map
onto the surviving coordinates is injective. -/
theorem erasure_full_span_iff_injective_eval {k b : ℕ} (r : Fin b → ℕ)
    (rows : ∀ j : Fin b, Fin (r j) → (Fin k → K)) (s : ℕ) :
    ErasureResilient r rows s ↔
      ∀ E : Finset (Σ j : Fin b, Fin (r j)), E.card ≤ s →
        Function.Injective (survEval r rows E) := by
  constructor
  · intro h E hE
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hspan := h E hE
    have hdot : ∀ v ∈ Submodule.span K
        { v : Fin k → K | ∃ e : Σ j : Fin b, Fin (r j), e ∉ E ∧ rows e.1 e.2 = v },
        ∑ i : Fin k, v i * x i = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨e, he, rfl⟩
        exact congrFun (LinearMap.mem_ker.mp hx) ⟨e, he⟩
      · simp
      · intro u w _ _ hu hw
        simp [add_mul, Finset.sum_add_distrib, hu, hw]
      · intro c u _ hu
        simp [mul_assoc, ← Finset.mul_sum, hu]
    funext i
    have hmem : Pi.single i (1 : K) ∈ Submodule.span K
        { v : Fin k → K | ∃ e : Σ j : Fin b, Fin (r j), e ∉ E ∧ rows e.1 e.2 = v } := by
      rw [hspan]; trivial
    have h1 := hdot (Pi.single i (1 : K)) hmem
    simpa [Pi.single_apply] using h1
  · intro h E hE
    by_contra hne
    let W := Submodule.span K
      { v : Fin k → K | ∃ e : Σ j : Fin b, Fin (r j), e ∉ E ∧ rows e.1 e.2 = v }
    have hlt : finrank K W < k := by
      have hle : finrank K W ≤ finrank K (Fin k → K) := Submodule.finrank_le W
      rw [Module.finrank_fin_fun] at hle
      refine lt_of_le_of_ne hle fun heq => hne ?_
      exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact heq)
    have hqpos : 0 < finrank K ((Fin k → K) ⧸ W) := by
      have hadd := Submodule.finrank_quotient_add_finrank W
      rw [Module.finrank_fin_fun] at hadd
      omega
    let fb := Module.finBasis K ((Fin k → K) ⧸ W)
    let φ : ((Fin k → K) ⧸ W) →ₗ[K] K := fb.coord ⟨0, hqpos⟩
    let ψ : (Fin k → K) →ₗ[K] K := φ.comp W.mkQ
    let x : Fin k → K := fun i => ψ (Pi.single i 1)
    have hx_eval : ∀ v : Fin k → K, ∑ i : Fin k, v i * x i = ψ v := by
      intro v
      conv_rhs => rw [show v = ∑ i : Fin k, v i • Pi.single i (1 : K) by
        ext j; simp [Pi.single_apply]]
      simp [map_sum, map_smul, smul_eq_mul, x]
    have hx_ker : survEval r rows E x = 0 := by
      funext e
      change ∑ i : Fin k, rows e.1.1 e.1.2 i * x i = 0
      rw [hx_eval]
      have hmem : rows e.1.1 e.1.2 ∈ W :=
        Submodule.subset_span ⟨e.1, e.2, rfl⟩
      simp [ψ, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hmem]
    have hx0 : x = 0 := h E hE (by rw [hx_ker, map_zero])
    obtain ⟨v₀, hv₀⟩ := Submodule.mkQ_surjective W (fb ⟨0, hqpos⟩)
    have hψ0 : ψ v₀ = 0 := by
      rw [← hx_eval v₀, hx0]
      simp
    have hψ1 : ψ v₀ = 1 := by
      change φ (W.mkQ v₀) = 1
      rw [hv₀]
      simp [φ]
    exact zero_ne_one (hψ0.symm.trans hψ1)

/-- **Constrained-Polymatroid Erasure Budget Necessity.**
If `rows` draws `r j` rows from subspace `U j ⊆ K^k` and deleting any `s` rows leaves
full rank `k`, then every subset `J` of families with positive collective private
dimension `privDim U J > 0` must supply at least `privDim U J + s` rows. -/
theorem polymatroid_erasure_necessity {k b : ℕ}
    (U : Fin b → Submodule K (Fin k → K))
    (r : Fin b → ℕ)
    (rows : ∀ j : Fin b, Fin (r j) → (Fin k → K))
    (hmem : ∀ j i, rows j i ∈ U j)
    (s : ℕ)
    (hres : ErasureResilient r rows s)
    (J : Finset (Fin b))
    (hp : 0 < privDim U J) :
    privDim U J + s ≤ ∑ j ∈ J, r j := by
  let W : Submodule K (Fin k → K) := ⨆ (j : Fin b) (_ : j ∉ J), U j
  let AJ : Finset (Σ j : Fin b, Fin (r j)) := J.sigma (fun j => Finset.univ)
  have hAJ_card : AJ.card = ∑ j ∈ J, r j := by
    simp [AJ, Finset.card_sigma]
  have hquot : finrank K ((Fin k → K) ⧸ W) = privDim U J := by
    have hadd := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun] at hadd
    change finrank K ((Fin k → K) ⧸ W) = k - finrank K W
    omega
  by_cases hs : s ≤ AJ.card
  · obtain ⟨E, hEAJ, hEcard⟩ := Finset.exists_subset_card_eq hs
    have htop := hres E (le_of_eq hEcard)
    let Srem : Finset (Σ j : Fin b, Fin (r j)) := AJ \ E
    have hSrem_card : Srem.card = AJ.card - s := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hEAJ, hEcard]
    classical
    let img : Finset ((Fin k → K) ⧸ W) := Srem.image (fun e => W.mkQ (rows e.1 e.2))
    let Qspan : Submodule K ((Fin k → K) ⧸ W) := Submodule.span K (img : Set ((Fin k → K) ⧸ W))
    have hQtop : Qspan = ⊤ := by
      rw [eq_top_iff]
      intro q _
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W q
      have hv : v ∈ Submodule.span K
          { v : Fin k → K | ∃ e : Σ j : Fin b, Fin (r j), e ∉ E ∧ rows e.1 e.2 = v } := by
        rw [htop]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨e, he, rfl⟩
        by_cases hj : e.1 ∈ J
        · have heS : e ∈ Srem := Finset.mem_sdiff.mpr ⟨Finset.mem_sigma.mpr ⟨hj, Finset.mem_univ _⟩, he⟩
          exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, heS, rfl⟩))
        · have hW : rows e.1 e.2 ∈ W :=
            Submodule.mem_iSup_of_mem e.1 (Submodule.mem_iSup_of_mem hj (hmem e.1 e.2))
          have hz : W.mkQ (rows e.1 e.2) = 0 := by
            simpa [Submodule.mkQ_apply] using (Submodule.Quotient.mk_eq_zero W).mpr hW
          rw [hz]
          exact Submodule.zero_mem _
      · simp
      · intro a b _ _ ha hb
        rw [map_add]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        rw [map_smul]; exact Submodule.smul_mem _ c ha
    have hle1 : finrank K ((Fin k → K) ⧸ W) ≤ Srem.card := by
      have h1 : finrank K ((Fin k → K) ⧸ W) = finrank K Qspan := by
        rw [hQtop, finrank_top]
      rw [h1]
      have h2 : finrank K Qspan ≤ (img : Set ((Fin k → K) ⧸ W)).toFinset.card :=
        finrank_span_le_card (R := K) (img : Set ((Fin k → K) ⧸ W))
      have htf : (img : Set ((Fin k → K) ⧸ W)).toFinset = img := by ext z; simp
      rw [htf] at h2
      exact le_trans h2 Finset.card_image_le
    omega
  · have htop := hres AJ (by omega)
    have hleW : (⊤ : Submodule K (Fin k → K)) ≤ W := by
      rw [← htop, Submodule.span_le]
      rintro _ ⟨e, he, rfl⟩
      have hj : e.1 ∉ J := fun hj => he (Finset.mem_sigma.mpr ⟨hj, Finset.mem_univ _⟩)
      exact Submodule.mem_iSup_of_mem e.1 (Submodule.mem_iSup_of_mem hj (hmem e.1 e.2))
    have hWtop : W = ⊤ := top_unique hleW
    have hdimW : finrank K W = k := by rw [hWtop, finrank_top, Module.finrank_fin_fun]
    unfold privDim at hp
    change 0 < k - finrank K W at hp
    omega

/-- **Fractional Packing Dual Lower Bound.**
Any nonnegative fractional packing `y` of subsets `J` with `∀ j, ∑_{J ∋ j} y J ≤ 1`
certifies `∑_{p J > 0} y J * (p J + s) ≤ ∑_j r j` in `ℚ`. -/
theorem polymatroid_dual_cert {b : ℕ}
    (r : Fin b → ℕ) (p : Finset (Fin b) → ℕ) (s : ℕ)
    (hnec : ∀ J : Finset (Fin b), 0 < p J → p J + s ≤ ∑ j ∈ J, r j)
    (y : Finset (Fin b) → ℚ)
    (hy_nonneg : ∀ J, 0 ≤ y J)
    (hy_pack : ∀ j : Fin b, ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin b) => j ∈ J), y J ≤ 1) :
    ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin b) => 0 < p J), y J * ((p J + s : ℕ) : ℚ) ≤
      ∑ j : Fin b, (r j : ℚ) := by
  have hstep1 :
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin b) => 0 < p J), y J * ((p J + s : ℕ) : ℚ) ≤
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin b) => 0 < p J),
        y J * (∑ j ∈ J, (r j : ℚ)) := by
    refine Finset.sum_le_sum fun J hJ => ?_
    have hpJ : 0 < p J := (Finset.mem_filter.mp hJ).2
    have hnat : ((p J + s : ℕ) : ℚ) ≤ ∑ j ∈ J, (r j : ℚ) := by
      exact_mod_cast hnec J hpJ
    exact mul_le_mul_of_nonneg_left hnat (hy_nonneg J)
  have hstep2 :
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin b) => 0 < p J),
        y J * (∑ j ∈ J, (r j : ℚ)) ≤
      ∑ J : Finset (Fin b), y J * (∑ j ∈ J, (r j : ℚ)) := by
    refine Finset.sum_le_univ_sum_of_nonneg fun J => ?_
    refine mul_nonneg (hy_nonneg J) ?_
    exact Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have hswap :
      ∑ J : Finset (Fin b), y J * (∑ j ∈ J, (r j : ℚ)) =
      ∑ j : Fin b, (r j : ℚ) *
        (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin b) => j ∈ J), y J) := by
    calc
      ∑ J : Finset (Fin b), y J * (∑ j ∈ J, (r j : ℚ))
          = ∑ J : Finset (Fin b), ∑ j ∈ J, y J * (r j : ℚ) := by
              refine Finset.sum_congr rfl fun J _ => Finset.mul_sum _ _ _
      _ = ∑ J : Finset (Fin b), ∑ j : Fin b, if j ∈ J then y J * (r j : ℚ) else 0 := by
              refine Finset.sum_congr rfl fun J _ => ?_
              rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ j : Fin b, ∑ J : Finset (Fin b), if j ∈ J then y J * (r j : ℚ) else 0 :=
              Finset.sum_comm
      _ = ∑ j : Fin b, ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin b) => j ∈ J),
            (r j : ℚ) * y J := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun J _ => by split_ifs <;> ring
      _ = ∑ j : Fin b, (r j : ℚ) *
            (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin b) => j ∈ J), y J) := by
              refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hstep3 :
      ∑ j : Fin b, (r j : ℚ) *
        (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin b) => j ∈ J), y J) ≤
      ∑ j : Fin b, (r j : ℚ) := by
    refine Finset.sum_le_sum fun j _ => ?_
    calc
      (r j : ℚ) * (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin b) => j ∈ J), y J)
          ≤ (r j : ℚ) * 1 := mul_le_mul_of_nonneg_left (hy_pack j) (Nat.cast_nonneg _)
      _ = (r j : ℚ) := mul_one _
  exact le_trans hstep1 (le_trans hstep2 (by rw [hswap]; exact hstep3))

/-- Combined subspace-to-fractional-packing certificate. -/
theorem polymatroid_erasure_dual {k b : ℕ}
    (U : Fin b → Submodule K (Fin k → K))
    (r : Fin b → ℕ)
    (rows : ∀ j : Fin b, Fin (r j) → (Fin k → K))
    (hmem : ∀ j i, rows j i ∈ U j)
    (s : ℕ)
    (hres : ErasureResilient r rows s)
    (y : Finset (Fin b) → ℚ)
    (hy_nonneg : ∀ J, 0 ≤ y J)
    (hy_pack : ∀ j : Fin b, ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin b) => j ∈ J), y J ≤ 1) :
    ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin b) => 0 < privDim U J),
        y J * ((privDim U J + s : ℕ) : ℚ) ≤
      ∑ j : Fin b, (r j : ℚ) :=
  polymatroid_dual_cert r (privDim U) s
    (fun J hp => polymatroid_erasure_necessity U r rows hmem s hres J hp)
    y hy_nonneg hy_pack

/-! ### Helper for coordinate-block subspaces (exact dimension computation) -/

/-- Coordinate-block subspace `coordBlock K S ⊆ (Fin k → K)`. -/
def coordBlock (K : Type*) [Field K] {k : ℕ} (S : Finset (Fin k)) : Submodule K (Fin k → K) where
  carrier := { x | ∀ i, i ∉ S → x i = 0 }
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
  smul_mem' := fun c x hx i hi => by simp [hx i hi]

lemma coordBlock_mono {k : ℕ} {S T : Finset (Fin k)} (h : S ⊆ T) :
    coordBlock K S ≤ coordBlock K T :=
  fun _ hx i hi => hx i (fun hs => hi (h hs))

lemma coordBlock_union {k : ℕ} (S T : Finset (Fin k)) :
    coordBlock K (S ∪ T) = coordBlock K S ⊔ coordBlock K T := by
  refine le_antisymm ?_ (sup_le (coordBlock_mono Finset.subset_union_left)
    (coordBlock_mono Finset.subset_union_right))
  intro x hx
  let y : Fin k → K := fun i => if i ∈ S then x i else 0
  refine Submodule.mem_sup.mpr ⟨y, ?_, x - y, ?_, by simp⟩
  · intro i hi; simp [y, hi]
  · intro i hi
    by_cases hs : i ∈ S
    · simp [y, hs]
    · simp [y, hs, hx i (by simp [hs, hi])]

lemma coordBlock_biUnion {k b : ℕ} (F : Finset (Fin b)) (S : Fin b → Finset (Fin k)) :
    coordBlock K (F.biUnion S) = ⨆ j ∈ F, coordBlock K (S j) := by
  induction F using Finset.induction_on with
  | empty =>
    ext x
    simp only [Finset.biUnion_empty, Finset.notMem_empty, iSup_false, iSup_bot,
      Submodule.mem_bot]
    constructor
    · intro hx; funext i; exact hx i (Finset.notMem_empty i)
    · rintro rfl i _; rfl
  | @insert j F hj ih =>
    rw [Finset.biUnion_insert, coordBlock_union, ih, Finset.iSup_insert]

lemma finrank_coordBlock {k : ℕ} (S : Finset (Fin k)) :
    finrank K (coordBlock K S) = S.card := by
  let e : coordBlock K S ≃ₗ[K] (↥S → K) :=
    { toFun := fun x i => x.val i.val
      invFun := fun x => ⟨fun i => if h : i ∈ S then x ⟨i, h⟩ else 0, by intro i hi; simp [hi]⟩
      left_inv := fun x => by
        apply Subtype.ext; funext i
        by_cases h : i ∈ S
        · simp [h]
        · simp [h, x.property i h]
      right_inv := fun x => by funext i; simp [i.property]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

lemma privDim_coordBlock {k b : ℕ} (S : Fin b → Finset (Fin k)) (J : Finset (Fin b)) :
    privDim (fun j => coordBlock K (S j)) J = k - (Jᶜ.biUnion S).card := by
  unfold privDim
  have heq : (⨆ (j : Fin b) (_ : j ∉ J), coordBlock K (S j) : Submodule K (Fin k → K)) =
      coordBlock K (Jᶜ.biUnion S) := by
    rw [coordBlock_biUnion]
    refine iSup_congr fun j => ?_
    simp [Finset.mem_compl]
  rw [heq, finrank_coordBlock]

lemma privDim_map_linearEquiv {k b : ℕ} (e : (Fin k → K) ≃ₗ[K] (Fin k → K))
    (U : Fin b → Submodule K (Fin k → K)) (J : Finset (Fin b)) :
    privDim (fun j => (U j).map (e : (Fin k → K) →ₗ[K] (Fin k → K))) J = privDim U J := by
  unfold privDim
  have hmap : (⨆ (j : Fin b) (_ : j ∉ J),
        (U j).map (e : (Fin k → K) →ₗ[K] (Fin k → K)) : Submodule K (Fin k → K)) =
      (⨆ (j : Fin b) (_ : j ∉ J), U j : Submodule K (Fin k → K)).map
        (e : (Fin k → K) →ₗ[K] (Fin k → K)) := by
    simp [Submodule.map_iSup]
  rw [hmap, LinearEquiv.finrank_map_eq]

/-! ### Concrete Instant Certificates: `30`, `34`, `44` for the 5-family `bank.json` subspaces -/

/-- Support blocks of the 5 families in `bank.json` (26 unknown odd Walsh modes,
ordered as: `U₀` = `{0..3}` (`35,37,41,49`), `U₁` = `{4..9}` (`47,44,42,14,38,62`),
`U₂` = `{8..13}` (`38,62,55,52,50,22`), `U₃` = `{14..19}` (`26,25,31,19,11,59`),
`U₄` = `{20..25}` (`61,7,56,13,21,28`) before the upper-triangular `bank.json` shear). -/
def bankBlocks : Fin 5 → Finset (Fin 26)
  | ⟨0, _⟩ => Finset.univ.filter fun i : Fin 26 => i.val < 4
  | ⟨1, _⟩ => Finset.univ.filter fun i : Fin 26 => 4 ≤ i.val ∧ i.val < 10
  | ⟨2, _⟩ => Finset.univ.filter fun i : Fin 26 => 8 ≤ i.val ∧ i.val < 14
  | ⟨3, _⟩ => Finset.univ.filter fun i : Fin 26 => 14 ≤ i.val ∧ i.val < 20
  | ⟨4, _⟩ => Finset.univ.filter fun i : Fin 26 => 20 ≤ i.val

/-- Invertible upper-triangular shear realizing the exact 5th mixed family
`χ₁₃ + χ₃₄₅₆` coupling of `bank.json` (`21↦+9`, `23↦+11`, `24↦+5`, `25↦+1`),
leaving families 1–4 invariant over every field `K`. -/
def bankShear (K : Type*) [Field K] : (Fin 26 → K) ≃ₗ[K] (Fin 26 → K) where
  toFun x i :=
    if i = 9 then x i + x 21
    else if i = 11 then x i + x 23
    else if i = 5 then x i + x 24
    else if i = 1 then x i + x 25
    else x i
  invFun y i :=
    if i = 9 then y i - y 21
    else if i = 11 then y i - y 23
    else if i = 5 then y i - y 24
    else if i = 1 then y i - y 25
    else y i
  left_inv x := by
    funext i
    dsimp only
    by_cases h9 : i = 9
    · subst h9; simp
    by_cases h11 : i = 11
    · subst h11; simp
    by_cases h5 : i = 5
    · subst h5; simp
    by_cases h1 : i = 1
    · subst h1; simp
    simp [h9, h11, h5, h1]
  right_inv y := by
    funext i
    dsimp only
    by_cases h9 : i = 9
    · subst h9; simp
    by_cases h11 : i = 11
    · subst h11; simp
    by_cases h5 : i = 5
    · subst h5; simp
    by_cases h1 : i = 1
    · subst h1; simp
    simp [h9, h11, h5, h1]
  map_add' x y := by
    funext i
    dsimp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    funext i
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The exact 5 legal subspaces of `bank.json` inside `K^26` (over any field `K`). -/
def bankSubspaces (K : Type*) [Field K] : Fin 5 → Submodule K (Fin 26 → K) :=
  fun j => (coordBlock K (bankBlocks j)).map (bankShear K : (Fin 26 → K) →ₗ[K] (Fin 26 → K))

lemma bank_privDim_eq (J : Finset (Fin 5)) :
    privDim (bankSubspaces K) J = (Jᶜ.biUnion bankBlocks)ᶜ.card := by
  unfold bankSubspaces
  rw [privDim_map_linearEquiv, privDim_coordBlock]
  have hc := Finset.card_compl (Jᶜ.biUnion bankBlocks)
  simp only [Fintype.card_fin] at hc
  omega

/-- Cardinality of a contiguous interval `{ i : Fin 26 | a ≤ i.val ∧ i.val < a + len }`. -/
lemma card_fin26_range (a len : ℕ) (h : a + len ≤ 26) :
    (Finset.univ.filter fun i : Fin 26 => a ≤ i.val ∧ i.val < a + len).card = len := by
  let f : Fin len ↪ Fin 26 :=
    { toFun := fun t => ⟨a + t.val, by omega⟩
      inj' := fun t₁ t₂ ht => Fin.ext (by
        have hval : a + t₁.val = a + t₂.val := congrArg Fin.val ht
        omega) }
  have heq : (Finset.univ.filter fun i : Fin 26 => a ≤ i.val ∧ i.val < a + len) =
      Finset.univ.map f := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨i.val - a, by omega⟩, Fin.ext (by change a + (i.val - a) = i.val; omega)⟩
    · rintro ⟨t, rfl⟩
      have ht := t.isLt
      exact ⟨by change a ≤ a + t.val; omega, by change a + t.val < a + len; omega⟩
  rw [heq, Finset.card_map, Finset.card_fin]

lemma mem_bankBlocks (j : Fin 5) (i : Fin 26) :
    i ∈ bankBlocks j ↔
      (j.val = 0 ∧ i.val < 4) ∨
      (j.val = 1 ∧ 4 ≤ i.val ∧ i.val < 10) ∨
      (j.val = 2 ∧ 8 ≤ i.val ∧ i.val < 14) ∨
      (j.val = 3 ∧ 14 ≤ i.val ∧ i.val < 20) ∨
      (j.val = 4 ∧ 20 ≤ i.val) := by
  fin_cases j <;> simp [bankBlocks]

lemma bank_privDim_0 : privDim (bankSubspaces K) ({0} : Finset (Fin 5)) = 4 := by
  rw [bank_privDim_eq]
  have heq : (({0} : Finset (Fin 5))ᶜ.biUnion bankBlocks)ᶜ =
      Finset.univ.filter fun i : Fin 26 => 0 ≤ i.val ∧ i.val < 0 + 4 := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists, not_and]
    constructor
    · intro hall
      have hi := i.isLt
      have h1 : ¬ (4 ≤ i.val ∧ i.val < 10) := fun h =>
        hall 1 (by decide) (by rw [mem_bankBlocks]; right; left; exact ⟨rfl, h⟩)
      have h2 : ¬ (8 ≤ i.val ∧ i.val < 14) := fun h =>
        hall 2 (by decide) (by rw [mem_bankBlocks]; right; right; left; exact ⟨rfl, h⟩)
      have h3 : ¬ (14 ≤ i.val ∧ i.val < 20) := fun h =>
        hall 3 (by decide) (by rw [mem_bankBlocks]; right; right; right; left; exact ⟨rfl, h⟩)
      have h4 : ¬ (20 ≤ i.val) := fun h =>
        hall 4 (by decide) (by rw [mem_bankBlocks]; right; right; right; right; exact ⟨rfl, h⟩)
      omega
    · rintro ⟨_, hlt⟩ j hj hmem
      rw [mem_bankBlocks] at hmem
      have hjne : j.val ≠ 0 := fun h => hj (Fin.ext h)
      omega
  rw [heq]; exact card_fin26_range 0 4 (by omega)

lemma bank_privDim_1 : privDim (bankSubspaces K) ({1} : Finset (Fin 5)) = 4 := by
  rw [bank_privDim_eq]
  have heq : (({1} : Finset (Fin 5))ᶜ.biUnion bankBlocks)ᶜ =
      Finset.univ.filter fun i : Fin 26 => 4 ≤ i.val ∧ i.val < 4 + 4 := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists, not_and]
    constructor
    · intro hall
      have hi := i.isLt
      have h0 : ¬ i.val < 4 := fun h =>
        hall 0 (by decide) (by rw [mem_bankBlocks]; left; exact ⟨rfl, h⟩)
      have h2 : ¬ (8 ≤ i.val ∧ i.val < 14) := fun h =>
        hall 2 (by decide) (by rw [mem_bankBlocks]; right; right; left; exact ⟨rfl, h⟩)
      have h3 : ¬ (14 ≤ i.val ∧ i.val < 20) := fun h =>
        hall 3 (by decide) (by rw [mem_bankBlocks]; right; right; right; left; exact ⟨rfl, h⟩)
      have h4 : ¬ (20 ≤ i.val) := fun h =>
        hall 4 (by decide) (by rw [mem_bankBlocks]; right; right; right; right; exact ⟨rfl, h⟩)
      omega
    · rintro ⟨hlo, hhi⟩ j hj hmem
      rw [mem_bankBlocks] at hmem
      have hjne : j.val ≠ 1 := fun h => hj (Fin.ext h)
      omega
  rw [heq]; exact card_fin26_range 4 4 (by omega)

lemma bank_privDim_2 : privDim (bankSubspaces K) ({2} : Finset (Fin 5)) = 4 := by
  rw [bank_privDim_eq]
  have heq : (({2} : Finset (Fin 5))ᶜ.biUnion bankBlocks)ᶜ =
      Finset.univ.filter fun i : Fin 26 => 10 ≤ i.val ∧ i.val < 10 + 4 := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists, not_and]
    constructor
    · intro hall
      have hi := i.isLt
      have h0 : ¬ i.val < 4 := fun h =>
        hall 0 (by decide) (by rw [mem_bankBlocks]; left; exact ⟨rfl, h⟩)
      have h1 : ¬ (4 ≤ i.val ∧ i.val < 10) := fun h =>
        hall 1 (by decide) (by rw [mem_bankBlocks]; right; left; exact ⟨rfl, h⟩)
      have h3 : ¬ (14 ≤ i.val ∧ i.val < 20) := fun h =>
        hall 3 (by decide) (by rw [mem_bankBlocks]; right; right; right; left; exact ⟨rfl, h⟩)
      have h4 : ¬ (20 ≤ i.val) := fun h =>
        hall 4 (by decide) (by rw [mem_bankBlocks]; right; right; right; right; exact ⟨rfl, h⟩)
      omega
    · rintro ⟨hlo, hhi⟩ j hj hmem
      rw [mem_bankBlocks] at hmem
      have hjne : j.val ≠ 2 := fun h => hj (Fin.ext h)
      omega
  rw [heq]; exact card_fin26_range 10 4 (by omega)

lemma bank_privDim_3 : privDim (bankSubspaces K) ({3} : Finset (Fin 5)) = 6 := by
  rw [bank_privDim_eq]
  have heq : (({3} : Finset (Fin 5))ᶜ.biUnion bankBlocks)ᶜ =
      Finset.univ.filter fun i : Fin 26 => 14 ≤ i.val ∧ i.val < 14 + 6 := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists, not_and]
    constructor
    · intro hall
      have hi := i.isLt
      have h0 : ¬ i.val < 4 := fun h =>
        hall 0 (by decide) (by rw [mem_bankBlocks]; left; exact ⟨rfl, h⟩)
      have h1 : ¬ (4 ≤ i.val ∧ i.val < 10) := fun h =>
        hall 1 (by decide) (by rw [mem_bankBlocks]; right; left; exact ⟨rfl, h⟩)
      have h2 : ¬ (8 ≤ i.val ∧ i.val < 14) := fun h =>
        hall 2 (by decide) (by rw [mem_bankBlocks]; right; right; left; exact ⟨rfl, h⟩)
      have h4 : ¬ (20 ≤ i.val) := fun h =>
        hall 4 (by decide) (by rw [mem_bankBlocks]; right; right; right; right; exact ⟨rfl, h⟩)
      omega
    · rintro ⟨hlo, hhi⟩ j hj hmem
      rw [mem_bankBlocks] at hmem
      have hjne : j.val ≠ 3 := fun h => hj (Fin.ext h)
      omega
  rw [heq]; exact card_fin26_range 14 6 (by omega)

lemma bank_privDim_4 : privDim (bankSubspaces K) ({4} : Finset (Fin 5)) = 6 := by
  rw [bank_privDim_eq]
  have heq : (({4} : Finset (Fin 5))ᶜ.biUnion bankBlocks)ᶜ =
      Finset.univ.filter fun i : Fin 26 => 20 ≤ i.val ∧ i.val < 20 + 6 := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists, not_and]
    constructor
    · intro hall
      have hi := i.isLt
      have h0 : ¬ i.val < 4 := fun h =>
        hall 0 (by decide) (by rw [mem_bankBlocks]; left; exact ⟨rfl, h⟩)
      have h1 : ¬ (4 ≤ i.val ∧ i.val < 10) := fun h =>
        hall 1 (by decide) (by rw [mem_bankBlocks]; right; left; exact ⟨rfl, h⟩)
      have h2 : ¬ (8 ≤ i.val ∧ i.val < 14) := fun h =>
        hall 2 (by decide) (by rw [mem_bankBlocks]; right; right; left; exact ⟨rfl, h⟩)
      have h3 : ¬ (14 ≤ i.val ∧ i.val < 20) := fun h =>
        hall 3 (by decide) (by rw [mem_bankBlocks]; right; right; right; left; exact ⟨rfl, h⟩)
      omega
    · rintro ⟨hlo, hhi⟩ j hj hmem
      rw [mem_bankBlocks] at hmem
      have hjne : j.val ≠ 4 := fun h => hj (Fin.ext h)
      omega
  rw [heq]; exact card_fin26_range 20 6 (by omega)

lemma bank_privDim_12 :
    privDim (bankSubspaces K) ({1, 2} : Finset (Fin 5)) = 10 := by
  rw [bank_privDim_eq]
  have heq : (({1, 2} : Finset (Fin 5))ᶜ.biUnion bankBlocks)ᶜ =
      Finset.univ.filter fun i : Fin 26 => 4 ≤ i.val ∧ i.val < 4 + 10 := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and, not_or]
    constructor
    · intro hall
      have hi := i.isLt
      have h0 : ¬ i.val < 4 := fun h =>
        hall 0 ⟨by decide, by decide⟩ (by rw [mem_bankBlocks]; left; exact ⟨rfl, h⟩)
      have h3 : ¬ (14 ≤ i.val ∧ i.val < 20) := fun h =>
        hall 3 ⟨by decide, by decide⟩ (by rw [mem_bankBlocks]; right; right; right; left; exact ⟨rfl, h⟩)
      have h4 : ¬ (20 ≤ i.val) := fun h =>
        hall 4 ⟨by decide, by decide⟩ (by rw [mem_bankBlocks]; right; right; right; right; exact ⟨rfl, h⟩)
      omega
    · rintro ⟨hlo, hhi⟩ j ⟨hj1, hj2⟩ hmem
      rw [mem_bankBlocks] at hmem
      have h1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
      have h2 : j.val ≠ 2 := fun h => hj2 (Fin.ext h)
      omega
  rw [heq]; exact card_fin26_range 4 10 (by omega)

/-- **Concrete Certificate `30` (`s = 1` erasure resilience on `bank.json`, 4-block partition):**
Partition `{0}, {1,2}, {3}, {4}` has private dimensions `4, 10, 6, 6`, giving
`(4+1) + (10+1) + (6+1) + (6+1) = 30 ≤ ∑ r_j`. -/
theorem bank_erasure_cert_30 (r : Fin 5 → ℕ)
    (rows : ∀ j : Fin 5, Fin (r j) → (Fin 26 → K))
    (hmem : ∀ j i, rows j i ∈ bankSubspaces K j)
    (hres : ErasureResilient r rows 1) :
    30 ≤ ∑ j : Fin 5, r j := by
  have h0 := polymatroid_erasure_necessity (bankSubspaces K) r rows hmem 1 hres
    ({0} : Finset (Fin 5)) (by rw [bank_privDim_0]; omega)
  have h12 := polymatroid_erasure_necessity (bankSubspaces K) r rows hmem 1 hres
    ({1, 2} : Finset (Fin 5)) (by rw [bank_privDim_12]; omega)
  have h3 := polymatroid_erasure_necessity (bankSubspaces K) r rows hmem 1 hres
    ({3} : Finset (Fin 5)) (by rw [bank_privDim_3]; omega)
  have h4 := polymatroid_erasure_necessity (bankSubspaces K) r rows hmem 1 hres
    ({4} : Finset (Fin 5)) (by rw [bank_privDim_4]; omega)
  rw [bank_privDim_0] at h0
  rw [bank_privDim_12] at h12
  rw [bank_privDim_3] at h3
  rw [bank_privDim_4] at h4
  simp only [Fin.sum_univ_five, Finset.sum_singleton,
    Finset.sum_pair (by decide : (1 : Fin 5) ≠ 2)] at h0 h12 h3 h4 ⊢
  omega

/-- **Concrete Certificate `34` (`s = 2` erasure resilience / 1-error correction on `bank.json`):**
Both the 5-singleton partition (`(4+2)+(4+2)+(4+2)+(6+2)+(6+2)`) and the 4-block partition
(`(4+2)+(10+2)+(6+2)+(6+2)`) certify `34 ≤ ∑ r_j`. -/
theorem bank_erasure_cert_34 (r : Fin 5 → ℕ)
    (rows : ∀ j : Fin 5, Fin (r j) → (Fin 26 → K))
    (hmem : ∀ j i, rows j i ∈ bankSubspaces K j)
    (hres : ErasureResilient r rows 2) :
    34 ≤ ∑ j : Fin 5, r j := by
  have h0 := polymatroid_erasure_necessity (bankSubspaces K) r rows hmem 2 hres
    ({0} : Finset (Fin 5)) (by rw [bank_privDim_0]; omega)
  have h1 := polymatroid_erasure_necessity (bankSubspaces K) r rows hmem 2 hres
    ({1} : Finset (Fin 5)) (by rw [bank_privDim_1]; omega)
  have h2 := polymatroid_erasure_necessity (bankSubspaces K) r rows hmem 2 hres
    ({2} : Finset (Fin 5)) (by rw [bank_privDim_2]; omega)
  have h3 := polymatroid_erasure_necessity (bankSubspaces K) r rows hmem 2 hres
    ({3} : Finset (Fin 5)) (by rw [bank_privDim_3]; omega)
  have h4 := polymatroid_erasure_necessity (bankSubspaces K) r rows hmem 2 hres
    ({4} : Finset (Fin 5)) (by rw [bank_privDim_4]; omega)
  rw [bank_privDim_0] at h0; rw [bank_privDim_1] at h1; rw [bank_privDim_2] at h2
  rw [bank_privDim_3] at h3; rw [bank_privDim_4] at h4
  simp only [Fin.sum_univ_five, Finset.sum_singleton] at h0 h1 h2 h3 h4 ⊢
  omega

/-- **Concrete Certificate `44` (`s = 4` erasure resilience / 2-error correction on `bank.json`):**
The 5-singleton packing gives `(4+4)+(4+4)+(4+4)+(6+4)+(6+4) = 44 ≤ ∑ r_j`
(beating the 4-block bound `42`). -/
theorem bank_erasure_cert_44 (r : Fin 5 → ℕ)
    (rows : ∀ j : Fin 5, Fin (r j) → (Fin 26 → K))
    (hmem : ∀ j i, rows j i ∈ bankSubspaces K j)
    (hres : ErasureResilient r rows 4) :
    44 ≤ ∑ j : Fin 5, r j := by
  have h0 := polymatroid_erasure_necessity (bankSubspaces K) r rows hmem 4 hres
    ({0} : Finset (Fin 5)) (by rw [bank_privDim_0]; omega)
  have h1 := polymatroid_erasure_necessity (bankSubspaces K) r rows hmem 4 hres
    ({1} : Finset (Fin 5)) (by rw [bank_privDim_1]; omega)
  have h2 := polymatroid_erasure_necessity (bankSubspaces K) r rows hmem 4 hres
    ({2} : Finset (Fin 5)) (by rw [bank_privDim_2]; omega)
  have h3 := polymatroid_erasure_necessity (bankSubspaces K) r rows hmem 4 hres
    ({3} : Finset (Fin 5)) (by rw [bank_privDim_3]; omega)
  have h4 := polymatroid_erasure_necessity (bankSubspaces K) r rows hmem 4 hres
    ({4} : Finset (Fin 5)) (by rw [bank_privDim_4]; omega)
  rw [bank_privDim_0] at h0; rw [bank_privDim_1] at h1; rw [bank_privDim_2] at h2
  rw [bank_privDim_3] at h3; rw [bank_privDim_4] at h4
  simp only [Fin.sum_univ_five, Finset.sum_singleton] at h0 h1 h2 h3 h4 ⊢
  omega

/-! ### Non-Uncrossing Fractional Gap Certificate (`k = 3, b = 3, s = 4 ⇒ m* ≥ 8 > 7`) -/

/-- Coordinate hyperplanes in `K^3`: `U_j = { x : x_j = 0 } = coordBlock (univ.erase j)`. -/
def hyperplaneBlocks : Fin 3 → Finset (Fin 3) := fun j => Finset.univ.erase j

def hyperplaneSubspaces (K : Type*) [Field K] : Fin 3 → Submodule K (Fin 3 → K) :=
  fun j => coordBlock K (hyperplaneBlocks j)

lemma hyperplane_privDim (J : Finset (Fin 3)) :
    privDim (hyperplaneSubspaces K) J = 3 - (Jᶜ.biUnion hyperplaneBlocks).card :=
  privDim_coordBlock hyperplaneBlocks J

lemma hyperplane_privDim_of_card_le_one (J : Finset (Fin 3)) (hJ : J.card ≤ 1) :
    privDim (hyperplaneSubspaces K) J = 0 := by
  rw [hyperplane_privDim]
  have hcompl : 2 ≤ Jᶜ.card := by
    have hc := Finset.card_compl J
    simp only [Fintype.card_fin] at hc
    omega
  have huniv : Jᶜ.biUnion hyperplaneBlocks = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_compl, Finset.mem_univ, iff_true,
      hyperplaneBlocks, Finset.mem_erase, and_true]
    have hgt : 1 < Jᶜ.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    by_cases hia : i = a
    · exact ⟨b, Finset.mem_compl.mp hb, hia ▸ hab⟩
    · exact ⟨a, Finset.mem_compl.mp ha, hia⟩
  rw [huniv, Finset.card_univ, Fintype.card_fin]

lemma hyperplane_privDim_of_card_eq_two (J : Finset (Fin 3)) (hJ : J.card = 2) :
    privDim (hyperplaneSubspaces K) J = 1 := by
  rw [hyperplane_privDim]
  have hcompl : Jᶜ.card = 1 := by
    have hc := Finset.card_compl J
    simp only [Fintype.card_fin] at hc
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcompl
  rw [ha, Finset.singleton_biUnion, hyperplaneBlocks,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

lemma hyperplane_privDim_le_three (J : Finset (Fin 3)) :
    privDim (hyperplaneSubspaces K) J ≤ 3 := by
  rw [hyperplane_privDim]; omega

/-- **Non-Uncrossing Fractional Gap (`k = 3, b = 3, s = 4 ⇒ m* ≥ 8`):**
Here `p({j}) = 0`, `p({i,j}) = 1`, `p(univ) = 3`. Every integral disjoint packing of sets
with `p(J) > 0` attains at most `7`, whereas the fractional packing `y = 1/2` on the
three pairs certifies `15/2 ≤ ∑ r_j`, forcing `8 ≤ ∑ r_j`. -/
theorem non_uncrossing_fractional_gap_8 (r : Fin 3 → ℕ)
    (rows : ∀ j : Fin 3, Fin (r j) → (Fin 3 → K))
    (hmem : ∀ j i, rows j i ∈ hyperplaneSubspaces K j)
    (hres : ErasureResilient r rows 4) :
    8 ≤ ∑ j : Fin 3, r j := by
  let P01 : Finset (Fin 3) := {0, 1}
  let P02 : Finset (Fin 3) := {0, 2}
  let P12 : Finset (Fin 3) := {1, 2}
  let pairs : Finset (Finset (Fin 3)) := {P01, P02, P12}
  let y : Finset (Fin 3) → ℚ := fun J => if J ∈ pairs then (1 : ℚ) / 2 else 0
  have hP01 : P01.card = 2 := Finset.card_pair (by decide)
  have hP02 : P02.card = 2 := Finset.card_pair (by decide)
  have hP12 : P12.card = 2 := Finset.card_pair (by decide)
  have hp01 : privDim (hyperplaneSubspaces K) P01 = 1 :=
    hyperplane_privDim_of_card_eq_two P01 hP01
  have hp02 : privDim (hyperplaneSubspaces K) P02 = 1 :=
    hyperplane_privDim_of_card_eq_two P02 hP02
  have hp12 : privDim (hyperplaneSubspaces K) P12 = 1 :=
    hyperplane_privDim_of_card_eq_two P12 hP12
  have hne01_02 : P01 ≠ P02 := by decide
  have hne01_12 : P01 ≠ P12 := by decide
  have hne02_12 : P02 ≠ P12 := by decide
  have hy_nonneg : ∀ J, 0 ≤ y J := by
    intro J; dsimp [y]; split_ifs <;> norm_num
  have hy_pack : ∀ j : Fin 3,
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin 3) => j ∈ J), y J ≤ 1 := by
    intro j
    have hsub :
        ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin 3) => j ∈ J), y J =
        ∑ J ∈ pairs.filter (fun J : Finset (Fin 3) => j ∈ J), (1 : ℚ) / 2 := by
      rw [← Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ pairs))]
      · refine Finset.sum_congr rfl fun J hJ => ?_
        have hJp : J ∈ pairs := (Finset.mem_filter.mp hJ).1
        simp [y, hJp]
      · intro J hJu hnot
        have hjJ : j ∈ J := (Finset.mem_filter.mp hJu).2
        have hJp : J ∉ pairs := fun hp => hnot (Finset.mem_filter.mpr ⟨hp, hjJ⟩)
        simp [y, hJp]
    rw [hsub]
    fin_cases j
    · change ∑ J ∈ pairs with (0 : Fin 3) ∈ J, (1 : ℚ) / 2 ≤ 1
      have hf : pairs.filter (fun J : Finset (Fin 3) => (0 : Fin 3) ∈ J) = {P01, P02} := by
        ext J; simp only [Finset.mem_filter, pairs, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h0⟩
          · left; rfl
          · right; rfl
          · exfalso; simp [P12] at h0
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, by simp [P01]⟩
          · exact ⟨Or.inr (Or.inl rfl), by simp [P02]⟩
      rw [hf, Finset.sum_pair hne01_02]; norm_num
    · change ∑ J ∈ pairs with (1 : Fin 3) ∈ J, (1 : ℚ) / 2 ≤ 1
      have hf : pairs.filter (fun J : Finset (Fin 3) => (1 : Fin 3) ∈ J) = {P01, P12} := by
        ext J; simp only [Finset.mem_filter, pairs, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h1⟩
          · left; rfl
          · exfalso; simp [P02] at h1
          · right; rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, by simp [P01]⟩
          · exact ⟨Or.inr (Or.inr rfl), by simp [P12]⟩
      rw [hf, Finset.sum_pair hne01_12]; norm_num
    · change ∑ J ∈ pairs with (2 : Fin 3) ∈ J, (1 : ℚ) / 2 ≤ 1
      have hf : pairs.filter (fun J : Finset (Fin 3) => (2 : Fin 3) ∈ J) = {P02, P12} := by
        ext J; simp only [Finset.mem_filter, pairs, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h2⟩
          · exfalso; simp [P01] at h2
          · left; rfl
          · right; rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), by simp [P02]⟩
          · exact ⟨Or.inr (Or.inr rfl), by simp [P12]⟩
      rw [hf, Finset.sum_pair hne02_12]; norm_num
  have hdual := polymatroid_erasure_dual (hyperplaneSubspaces K) r rows hmem 4 hres y hy_nonneg hy_pack
  have hpairs_sub : pairs ⊆ Finset.univ.filter (fun J : Finset (Fin 3) => 0 < privDim (hyperplaneSubspaces K) J) := by
    intro J hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [pairs, Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl | rfl
    · rw [hp01]; omega
    · rw [hp02]; omega
    · rw [hp12]; omega
  have hlhs :
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin 3) => 0 < privDim (hyperplaneSubspaces K) J),
        y J * ((privDim (hyperplaneSubspaces K) J + 4 : ℕ) : ℚ) = (15 : ℚ) / 2 := by
    rw [← Finset.sum_subset hpairs_sub]
    · rw [Finset.sum_insert (by simp [hne01_02, hne01_12]),
          Finset.sum_insert (by simp [hne02_12]), Finset.sum_singleton]
      simp only [y, pairs, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte,
        hp01, hp02, hp12]
      norm_num
    · intro J _ hnot
      simp [y, hnot]
  rw [hlhs] at hdual
  have hq : (15 : ℚ) / 2 ≤ ((∑ j : Fin 3, r j : ℕ) : ℚ) := by
    simpa [Nat.cast_sum] using hdual
  have h2 : (15 : ℚ) ≤ 2 * ((∑ j : Fin 3, r j : ℕ) : ℚ) := by linarith
  have hnat : 15 ≤ 2 * ∑ j : Fin 3, r j := by exact_mod_cast h2
  omega

/-- Every pairwise-disjoint (integral) packing of active subsets (`p(J) > 0`) in the
`k = 3, b = 3, s = 4` hyperplane instance has value at most `7`, proving the strict gap
`7 < 15/2 ≤ 8`. -/
theorem non_uncrossing_integral_packing_le_7 (ℱ : Finset (Finset (Fin 3)))
    (hact : ∀ J ∈ ℱ, 0 < privDim (hyperplaneSubspaces K) J)
    (hdisj : (ℱ : Set (Finset (Fin 3))).PairwiseDisjoint id) :
    ∑ J ∈ ℱ, (privDim (hyperplaneSubspaces K) J + 4) ≤ 7 := by
  have hcard_ge2 : ∀ J ∈ ℱ, 2 ≤ J.card := by
    intro J hJ
    by_contra hlt
    have hle1 : J.card ≤ 1 := by omega
    have hz := hyperplane_privDim_of_card_le_one (K := K) J hle1
    have hp := hact J hJ
    omega
  have hFcard : ℱ.card ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨A, hA, B, hB, hne⟩ := Finset.one_lt_card.mp hgt
    have hd : Disjoint A B := hdisj hA hB hne
    have hle3 : (A ∪ B).card ≤ 3 := by
      simpa using Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint hd] at hle3
    have hA2 := hcard_ge2 A hA
    have hB2 := hcard_ge2 B hB
    omega
  rcases Finset.card_le_one_iff_subset_singleton.mp hFcard with ⟨A, hsub⟩
  rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
  · simp
  · rw [Finset.sum_singleton]
    have hle := hyperplane_privDim_le_three (K := K) A
    omega

end Polymatroid

/-! ============================================================================
## Part 2: Gale–CS Submatrix Conditioning Duality
============================================================================ -/

section GaleDuality

/-- Zero-extension of a vector supported on `T ⊆ Fin m`. -/
def extZero {m : ℕ} (T : Finset (Fin m)) (v : T → ℝ) : Fin m → ℝ :=
  fun i => if h : i ∈ T then v ⟨i, h⟩ else 0

lemma sum_sq_extZero {m : ℕ} (T : Finset (Fin m)) (v : T → ℝ) :
    ∑ i : Fin m, (extZero T v i) ^ 2 = ∑ i : T, (v i) ^ 2 := by
  rw [← Finset.sum_subset (Finset.subset_univ T)]
  · rw [← Finset.sum_coe_sort T (fun i => (extZero T v i) ^ 2)]
    refine Finset.sum_congr rfl fun i _ => by simp [extZero, i.property]
  · intro i _ hi
    simp [extZero, hi]

/-- Left-invertibility of a square matrix over `ℝ` implies right-invertibility. -/
lemma square_mul_eq_one_comm {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) (h : A * B = 1) :
    B * A = 1 := by
  have hinj : Function.Injective (Matrix.toLin' B) := by
    intro x y hxy
    have := congrArg (Matrix.toLin' A) hxy
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, h, Matrix.one_mulVec] at this
    exact this
  have hsurj : Function.Surjective (Matrix.toLin' B) :=
    LinearMap.injective_iff_surjective.mp hinj
  ext i j
  obtain ⟨x, hx⟩ := hsurj (Pi.single j 1)
  have h1 : (B * A).mulVec (Pi.single j 1) = Pi.single j 1 := by
    rw [← hx, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec x A B,
      h, Matrix.one_mulVec]
  have h2 := congrFun h1 i
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h2

/-- **Complementary Projector Completeness:**
If `Q ∈ ℝ^{m×k}` (`Qᵀ Q = I_k`) and `P ∈ ℝ^{d×m}` (`P Pᵀ = I_d`, `P Q = 0`) with `k + d = m`,
then `Q Qᵀ + Pᵀ P = I_m` follows automatically via square orthogonality `Uᵀ U = I ⇒ U Uᵀ = I`. -/
theorem complementary_projector_eq_one {m k d : ℕ} (hdim : k + d = m)
    (Q : Matrix (Fin m) (Fin k) ℝ) (P : Matrix (Fin d) (Fin m) ℝ)
    (hQ : Qᵀ * Q = 1) (hP : P * Pᵀ = 1) (hPQ : P * Q = 0) :
    Q * Qᵀ + Pᵀ * P = 1 := by
  let e : Fin k ⊕ Fin d ≃ Fin m := finSumFinEquiv.trans (finCongr hdim)
  let U : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j =>
      match e.symm j with
      | Sum.inl a => Q i a
      | Sum.inr b => P b i
  have hQP : Qᵀ * Pᵀ = 0 := by
    rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_zero]
  have hUtU : Uᵀ * U = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, U, Matrix.of_apply]
    cases h₁ : e.symm j₁ with
    | inl a₁ =>
      cases h₂ : e.symm j₂ with
      | inl a₂ =>
        have hq := congrFun (congrFun hQ a₁) a₂
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hq
        rw [hq]
        have hiff : a₁ = a₂ ↔ j₁ = j₂ := by
          constructor
          · rintro rfl; exact e.symm.injective (h₁.trans h₂.symm)
          · rintro rfl; exact Sum.inl.inj (h₁.symm.trans h₂)
        by_cases h : a₁ = a₂
        · simp [h, hiff.mp h]
        · simp [h, mt hiff.mpr h]
      | inr b₂ =>
        have hqp := congrFun (congrFun hQP a₁) b₂
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hqp
        have hne : j₁ ≠ j₂ := fun heq => by
          have := h₁.symm.trans (heq ▸ h₂); cases this
        simp [hqp, hne]
    | inr b₁ =>
      cases h₂ : e.symm j₂ with
      | inl a₂ =>
        have hpq := congrFun (congrFun hPQ b₁) a₂
        simp only [Matrix.mul_apply, Matrix.zero_apply] at hpq
        have hne : j₁ ≠ j₂ := fun heq => by
          have := h₁.symm.trans (heq ▸ h₂); cases this
        simp [hpq, hne]
      | inr b₂ =>
        have hp := congrFun (congrFun hP b₁) b₂
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hp
        rw [hp]
        have hiff : b₁ = b₂ ↔ j₁ = j₂ := by
          constructor
          · rintro rfl; exact e.symm.injective (h₁.trans h₂.symm)
          · rintro rfl; exact Sum.inr.inj (h₁.symm.trans h₂)
        by_cases h : b₁ = b₂
        · simp [h, hiff.mp h]
        · simp [h, mt hiff.mpr h]
  have hUUt : U * Uᵀ = 1 := square_mul_eq_one_comm Uᵀ U hUtU
  ext i₁ i₂
  have hcell := congrFun (congrFun hUUt i₁) i₂
  rw [Matrix.mul_apply] at hcell
  have hsum : (∑ j : Fin m, U i₁ j * Uᵀ j i₂) =
      ∑ s : Fin k ⊕ Fin d, U i₁ (e s) * Uᵀ (e s) i₂ := by
    exact (Equiv.sum_comp e (fun j => U i₁ j * Uᵀ j i₂)).symm
  rw [hsum, Fintype.sum_sum_type] at hcell
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply,
    Equiv.symm_apply_apply] at hcell ⊢
  exact hcell

/-- Norm identity for orthonormal-column `Q`: `‖Q x‖² = ‖x‖²`. -/
lemma norm_sq_mulVec_orthonormal {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ)
    (hQ : Qᵀ * Q = 1) (x : Fin k → ℝ) :
    ∑ i : Fin m, (Q.mulVec x i) ^ 2 = ∑ j : Fin k, (x j) ^ 2 := by
  have h1 : ∑ i : Fin m, (Q.mulVec x i) ^ 2 = dotProduct (Q.mulVec x) (Q.mulVec x) := by
    simp [dotProduct, sq]
  rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
    Matrix.one_mulVec]
  simp [dotProduct, sq]

/-- Pythagorean decomposition from `Q Qᵀ + Pᵀ P = 1`:
`‖Qᵀ v‖² + ‖P v‖² = ‖v‖²` for every `v : Fin m → ℝ`. -/
lemma norm_sq_projector_split {m k d : ℕ}
    (Q : Matrix (Fin m) (Fin k) ℝ) (P : Matrix (Fin d) (Fin m) ℝ)
    (hcomp : Q * Qᵀ + Pᵀ * P = 1) (v : Fin m → ℝ) :
    (∑ j : Fin k, (Qᵀ.mulVec v j) ^ 2) + (∑ r : Fin d, (P.mulVec v r) ^ 2) =
      ∑ i : Fin m, (v i) ^ 2 := by
  have hQterm : ∑ j : Fin k, (Qᵀ.mulVec v j) ^ 2 = dotProduct v ((Q * Qᵀ).mulVec v) := by
    calc ∑ j : Fin k, (Qᵀ.mulVec v j) ^ 2
        = dotProduct (Qᵀ.mulVec v) (Qᵀ.mulVec v) := by simp [dotProduct, sq]
      _ = dotProduct (v ᵥ* Q) (Qᵀ.mulVec v) := by rw [Matrix.mulVec_transpose]
      _ = dotProduct v (Q.mulVec (Qᵀ.mulVec v)) := (Matrix.dotProduct_mulVec v Q (Qᵀ.mulVec v)).symm
      _ = dotProduct v ((Q * Qᵀ).mulVec v) := by rw [Matrix.mulVec_mulVec]
  have hPterm : ∑ r : Fin d, (P.mulVec v r) ^ 2 = dotProduct v ((Pᵀ * P).mulVec v) := by
    calc ∑ r : Fin d, (P.mulVec v r) ^ 2
        = dotProduct (P.mulVec v) (P.mulVec v) := by simp [dotProduct, sq]
      _ = dotProduct (v ᵥ* Pᵀ) (P.mulVec v) := by rw [Matrix.vecMul_transpose]
      _ = dotProduct v (Pᵀ.mulVec (P.mulVec v)) := (Matrix.dotProduct_mulVec v Pᵀ (P.mulVec v)).symm
      _ = dotProduct v ((Pᵀ * P).mulVec v) := by rw [Matrix.mulVec_mulVec]
  rw [hQterm, hPterm, ← dotProduct_add, ← Matrix.add_mulVec, hcomp, Matrix.one_mulVec]
  simp [dotProduct, sq]

/-- **Gale–CS Submatrix Conditioning Identities (`gale_submatrix_identity`):**
For orthonormal-column `Q` (`Qᵀ Q = I_k`) and complementary left-nullspace `P`
(`P Pᵀ = I_d`, `P Q = 0`, `Q Qᵀ + Pᵀ P = I_m`), and every erasure subset `T ⊆ Fin m`:
1. `‖Q_{Tᶜ} x‖² = ‖x‖² - ‖Q_T x‖²` for all `x ∈ ℝ^k`,
2. `‖P_T v‖² = ‖v‖² - ‖Q_Tᵀ v‖²` for all `v ∈ ℝ^T`. -/
theorem gale_submatrix_identity {m k d : ℕ}
    (Q : Matrix (Fin m) (Fin k) ℝ) (P : Matrix (Fin d) (Fin m) ℝ)
    (hQ : Qᵀ * Q = 1) (hcomp : Q * Qᵀ + Pᵀ * P = 1)
    (T : Finset (Fin m)) :
    (∀ x : Fin k → ℝ,
      ∑ i ∈ Tᶜ, (Q.mulVec x i) ^ 2 = (∑ j : Fin k, (x j) ^ 2) - ∑ i ∈ T, (Q.mulVec x i) ^ 2) ∧
    (∀ v : T → ℝ,
      ∑ r : Fin d, (P.mulVec (extZero T v) r) ^ 2 =
        (∑ i : T, (v i) ^ 2) - ∑ j : Fin k, (Qᵀ.mulVec (extZero T v) j) ^ 2) := by
  constructor
  · intro x
    have hsplit : (∑ i ∈ T, (Q.mulVec x i) ^ 2) + (∑ i ∈ Tᶜ, (Q.mulVec x i) ^ 2) =
        ∑ i : Fin m, (Q.mulVec x i) ^ 2 := Finset.sum_add_sum_compl T (fun i => (Q.mulVec x i) ^ 2)
    rw [norm_sq_mulVec_orthonormal Q hQ x] at hsplit
    linarith
  · intro v
    have hsplit := norm_sq_projector_split Q P hcomp (extZero T v)
    rw [sum_sq_extZero] at hsplit
    linarith

/-- Adjoint operator-norm duality for the restricted submatrix `Q_T`:
`‖Q_T x‖² ≤ c ‖x‖²` for all `x` iff `‖Q_Tᵀ v‖² ≤ c ‖v‖²` for all `v ∈ ℝ^T` (when `0 ≤ c`). -/
lemma op_norm_sq_transpose_iff {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ)
    (T : Finset (Fin m)) {c : ℝ} (hc : 0 ≤ c) :
    (∀ x : Fin k → ℝ, ∑ i ∈ T, (Q.mulVec x i) ^ 2 ≤ c * ∑ j : Fin k, (x j) ^ 2) ↔
    (∀ v : T → ℝ, ∑ j : Fin k, (Qᵀ.mulVec (extZero T v) j) ^ 2 ≤ c * ∑ i : T, (v i) ^ 2) := by
  have hadj : ∀ (x : Fin k → ℝ) (v : T → ℝ),
      ∑ i : T, v i * Q.mulVec x i.1 = ∑ j : Fin k, Qᵀ.mulVec (extZero T v) j * x j := by
    intro x v
    have h1 : ∑ i : T, v i * Q.mulVec x i.1 = dotProduct (extZero T v) (Q.mulVec x) := by
      unfold dotProduct
      rw [← Finset.sum_subset (Finset.subset_univ T)]
      · rw [← Finset.sum_coe_sort T (fun i => extZero T v i * Q.mulVec x i)]
        refine Finset.sum_congr rfl fun i _ => by simp [extZero, i.property]
      · intro i _ hi; simp [extZero, hi]
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rfl
  constructor
  · intro hQ v
    let x : Fin k → ℝ := Qᵀ.mulVec (extZero T v)
    have hnx : 0 ≤ ∑ j : Fin k, (x j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases eq_or_lt_of_le hnx with hx0 | hxpos
    · rw [← hx0]
      exact mul_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have hcs : (∑ i : T, v i * Q.mulVec x i.1) ^ 2 ≤
          (∑ i : T, (v i) ^ 2) * (∑ i : T, (Q.mulVec x i.1) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun i => Q.mulVec x i.1)
      have hsq : ∑ i : T, v i * Q.mulVec x i.1 = ∑ j : Fin k, (x j) ^ 2 := by
        rw [hadj x v]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hTsum : ∑ i : T, (Q.mulVec x i.1) ^ 2 = ∑ i ∈ T, (Q.mulVec x i) ^ 2 :=
        Finset.sum_coe_sort T (fun i => (Q.mulVec x i) ^ 2)
      rw [hsq, hTsum] at hcs
      have hQx := hQ x
      have hmul : (∑ j : Fin k, (x j) ^ 2) ^ 2 ≤
          (∑ i : T, (v i) ^ 2) * (c * ∑ j : Fin k, (x j) ^ 2) :=
        le_trans hcs (mul_le_mul_of_nonneg_left hQx (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      nlinarith
  · intro hQt x
    let v : T → ℝ := fun i => Q.mulVec x i.1
    have hnv : 0 ≤ ∑ i : T, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hTsum : ∑ i ∈ T, (Q.mulVec x i) ^ 2 = ∑ i : T, (v i) ^ 2 :=
      (Finset.sum_coe_sort T (fun i => (Q.mulVec x i) ^ 2)).symm
    rw [hTsum]
    rcases eq_or_lt_of_le hnv with hv0 | hvpos
    · rw [← hv0]
      exact mul_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have hcs : (∑ j : Fin k, Qᵀ.mulVec (extZero T v) j * x j) ^ 2 ≤
          (∑ j : Fin k, (Qᵀ.mulVec (extZero T v) j) ^ 2) * (∑ j : Fin k, (x j) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Qᵀ.mulVec (extZero T v)) x
      have hsq : ∑ j : Fin k, Qᵀ.mulVec (extZero T v) j * x j = ∑ i : T, (v i) ^ 2 := by
        rw [← hadj x v]
        refine Finset.sum_congr rfl fun i _ => by simp [v, sq]
      rw [hsq] at hcs
      have hQtv := hQt v
      have hmul : (∑ i : T, (v i) ^ 2) ^ 2 ≤
          (c * ∑ i : T, (v i) ^ 2) * (∑ j : Fin k, (x j) ^ 2) :=
        le_trans hcs (mul_le_mul_of_nonneg_right hQtv (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      nlinarith

/-- **Exact Gale–CS Spectral Correspondence:**
For every `α ≤ 1`, `Q_{Tᶜ}` has smallest singular value squared `≥ α` iff `P_T` has
smallest singular value squared `≥ α`. -/
theorem gale_spectral_correspondence {m k d : ℕ}
    (Q : Matrix (Fin m) (Fin k) ℝ) (P : Matrix (Fin d) (Fin m) ℝ)
    (hQ : Qᵀ * Q = 1) (hcomp : Q * Qᵀ + Pᵀ * P = 1)
    (T : Finset (Fin m)) {α : ℝ} (hα : α ≤ 1) :
    (∀ x : Fin k → ℝ, α * ∑ j : Fin k, (x j) ^ 2 ≤ ∑ i ∈ Tᶜ, (Q.mulVec x i) ^ 2) ↔
    (∀ v : T → ℝ, α * ∑ i : T, (v i) ^ 2 ≤ ∑ r : Fin d, (P.mulVec (extZero T v) r) ^ 2) := by
  have hid := gale_submatrix_identity Q P hQ hcomp T
  have hc : 0 ≤ 1 - α := by linarith
  have h1 : (∀ x : Fin k → ℝ, α * ∑ j : Fin k, (x j) ^ 2 ≤ ∑ i ∈ Tᶜ, (Q.mulVec x i) ^ 2) ↔
      (∀ x : Fin k → ℝ, ∑ i ∈ T, (Q.mulVec x i) ^ 2 ≤ (1 - α) * ∑ j : Fin k, (x j) ^ 2) := by
    refine forall_congr' fun x => ?_
    rw [hid.1 x]
    constructor <;> intro h <;> linarith
  have h2 : (∀ v : T → ℝ, α * ∑ i : T, (v i) ^ 2 ≤ ∑ r : Fin d, (P.mulVec (extZero T v) r) ^ 2) ↔
      (∀ v : T → ℝ, ∑ j : Fin k, (Qᵀ.mulVec (extZero T v) j) ^ 2 ≤ (1 - α) * ∑ i : T, (v i) ^ 2) := by
    refine forall_congr' fun v => ?_
    rw [hid.2 v]
    constructor <;> intro h <;> linarith
  rw [h1, h2]
  exact op_norm_sq_transpose_iff Q T hc

/-- Exact equality of minimum singular values `σ_min(Q_{Tᶜ}) = σ_min(P_T)`
for every nonempty erasure set `T` when `k > 0`. -/
theorem gale_sigma_min_eq {m k d : ℕ} (hk : 0 < k)
    (Q : Matrix (Fin m) (Fin k) ℝ) (P : Matrix (Fin d) (Fin m) ℝ)
    (hQ : Qᵀ * Q = 1) (hcomp : Q * Qᵀ + Pᵀ * P = 1)
    (T : Finset (Fin m)) (hT : T.Nonempty) :
    Real.sqrt (sSup { α : ℝ | ∀ x : Fin k → ℝ, α * ∑ j : Fin k, (x j) ^ 2 ≤ ∑ i ∈ Tᶜ, (Q.mulVec x i) ^ 2 }) =
    Real.sqrt (sSup { α : ℝ | ∀ v : T → ℝ, α * ∑ i : T, (v i) ^ 2 ≤ ∑ r : Fin d, (P.mulVec (extZero T v) r) ^ 2 }) := by
  congr 2
  ext α
  change (∀ x : Fin k → ℝ, α * ∑ j : Fin k, (x j) ^ 2 ≤ ∑ i ∈ Tᶜ, (Q.mulVec x i) ^ 2) ↔
    (∀ v : T → ℝ, α * ∑ i : T, (v i) ^ 2 ≤ ∑ r : Fin d, (P.mulVec (extZero T v) r) ^ 2)
  by_cases hα : α ≤ 1
  · exact gale_spectral_correspondence Q P hQ hcomp T hα
  · push Not at hα
    have hid := gale_submatrix_identity Q P hQ hcomp T
    constructor
    · intro h
      exfalso
      let x₀ : Fin k → ℝ := Pi.single ⟨0, hk⟩ 1
      have hx0 : ∑ j : Fin k, (x₀ j) ^ 2 = 1 := by
        simp [x₀, Pi.single_apply]
      have h1 := h x₀
      rw [hid.1 x₀, hx0] at h1
      have hnn : 0 ≤ ∑ i ∈ T, (Q.mulVec x₀ i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    · intro h
      exfalso
      obtain ⟨t₀, ht₀⟩ := hT
      let v₀ : T → ℝ := fun t => if t.1 = t₀ then 1 else 0
      have hv0 : ∑ i : T, (v₀ i) ^ 2 = 1 := by
        have hmem : (⟨t₀, ht₀⟩ : T) ∈ (Finset.univ : Finset T) := Finset.mem_univ _
        rw [Finset.sum_eq_single ⟨t₀, ht₀⟩]
        · simp [v₀]
        · intro b _ hne
          have hb : b.1 ≠ t₀ := fun h => hne (Subtype.ext h)
          simp [v₀, hb]
        · intro h; exact (h hmem).elim
      have h1 := h v₀
      rw [hid.2 v₀, hv0] at h1
      have hnn : 0 ≤ ∑ j : Fin k, (Qᵀ.mulVec (extZero T v₀) j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith

end GaleDuality

/-! ============================================================================
## Part 3: Boolean Ball-Sparsity, `r = 2` Catalecticant Determinant &
##         Additive-Coherence Uncertainty Law
============================================================================ -/

section BooleanWalsh

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

/-- Sign bit map `ZMod 2 → K`: `0 ↦ 1`, `1 ↦ -1`. -/
def signBit (K : Type*) [Ring K] (a : ZMod 2) : K :=
  if a = 0 then 1 else -1

lemma signBit_zero (K : Type*) [Ring K] : signBit K 0 = 1 := rfl

lemma signBit_one (K : Type*) [Ring K] : signBit K 1 = -1 := by
  simp [signBit]

lemma signBit_add (K : Type*) [Ring K] (a b : ZMod 2) :
    signBit K (a + b) = signBit K a * signBit K b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp [signBit_zero]
  · simp [signBit_zero, signBit_one]
  · simp [signBit_zero, signBit_one]
  · rw [zmod2_add_self 1, signBit_zero, signBit_one]; simp

lemma signBit_mul_self (K : Type*) [Ring K] (a : ZMod 2) :
    signBit K a * signBit K a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · simp [signBit_zero]
  · simp [signBit_one]

/-- Binary inner product on `Fin n → ZMod 2`. -/
def dot2 {n : ℕ} (S x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, S i * x i

/-- Walsh character `χ_S(x) = (-1)^{⟨S, x⟩}` over any ring `K`. -/
def chi (K : Type*) [Ring K] {n : ℕ} (S x : Fin n → ZMod 2) : K :=
  signBit K (dot2 S x)

lemma chi_zero_right (K : Type*) [Ring K] {n : ℕ} (S : Fin n → ZMod 2) :
    chi K S 0 = 1 := by
  simp [chi, dot2, signBit]

lemma chi_zero_left (K : Type*) [Ring K] {n : ℕ} (x : Fin n → ZMod 2) :
    chi K 0 x = 1 := by
  simp [chi, dot2, signBit]

lemma chi_add_right (K : Type*) [Ring K] {n : ℕ} (S x y : Fin n → ZMod 2) :
    chi K S (x + y) = chi K S x * chi K S y := by
  unfold chi dot2
  rw [← signBit_add]
  congr 1
  simp [mul_add, Finset.sum_add_distrib]

lemma chi_add_left (K : Type*) [Ring K] {n : ℕ} (S T x : Fin n → ZMod 2) :
    chi K (S + T) x = chi K S x * chi K T x := by
  unfold chi dot2
  rw [← signBit_add]
  congr 1
  simp [add_mul, Finset.sum_add_distrib]

lemma chi_mul_self (K : Type*) [Ring K] {n : ℕ} (S x : Fin n → ZMod 2) :
    chi K S x * chi K S x = 1 :=
  signBit_mul_self K (dot2 S x)

/-- Standard basis vector `e_i` in `Fin n → ZMod 2`. -/
def basisVec {n : ℕ} (i : Fin n) : Fin n → ZMod 2 :=
  fun j => if j = i then 1 else 0

lemma basisVec_add_self {n : ℕ} (i : Fin n) : basisVec i + basisVec i = 0 := by
  funext j
  simp only [Pi.add_apply, Pi.zero_apply, basisVec]
  split_ifs
  · exact zmod2_add_self 1
  · simp

lemma chi_basisVec (K : Type*) [Ring K] {n : ℕ} (S : Fin n → ZMod 2) (i : Fin n) :
    chi K S (basisVec i) = signBit K (S i) := by
  unfold chi dot2 basisVec
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ i)).elim

/-- Hamming weight of `x : Fin n → ZMod 2`. -/
def weight {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ 0).card

lemma weight_zero {n : ℕ} : weight (0 : Fin n → ZMod 2) = 0 := by
  simp [weight]

lemma weight_add_basisVec_le {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    weight (x + basisVec i) ≤ weight x + 1 := by
  unfold weight
  have hsub : (Finset.univ.filter fun j : Fin n => (x + basisVec i) j ≠ 0) ⊆
      insert i (Finset.univ.filter fun j : Fin n => x j ≠ 0) := by
    intro j hj
    have hne : x j + basisVec i j ≠ 0 := (Finset.mem_filter.mp hj).2
    by_cases hji : j = i
    · exact Finset.mem_insert.mpr (Or.inl hji)
    · have hxj : x j ≠ 0 := by
        simpa [basisVec, hji] using hne
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩))
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

/-- **Boolean Ball-Sparsity Lower Bound (`ball_sparsity_lower_bound`):**
Over any field `K` with `2 ≠ 0`, any nonzero Walsh sum `∑ S ∈ 𝒮, w S * χ_S` vanishing on
the Hamming ball `B_d = { x | weight x ≤ d }` has support size `|𝒮| ≥ 2^{d+1}`. -/
theorem ball_sparsity_lower_bound {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} :
    ∀ (d : ℕ) (𝒮 : Finset (Fin n → ZMod 2)) (w : (Fin n → ZMod 2) → K),
      (∃ S ∈ 𝒮, w S ≠ 0) →
      (∀ x : Fin n → ZMod 2, weight x ≤ d → ∑ S ∈ 𝒮, w S * chi K S x = 0) →
      2 ^ (d + 1) ≤ 𝒮.card := by
  intro d
  induction d with
  | zero =>
    intro 𝒮 w ⟨S₀, hS₀, hw₀⟩ hvan
    have h0 := hvan 0 (by simp [weight_zero])
    simp only [chi_zero_right, mul_one] at h0
    have hne : ∃ S₁ ∈ 𝒮, S₁ ≠ S₀ ∧ w S₁ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsum : ∑ S ∈ 𝒮, w S = w S₀ := by
        rw [Finset.sum_eq_single S₀]
        · intro S hS hne; exact hall S hS hne
        · intro h; exact (h hS₀).elim
      rw [hsum] at h0
      exact hw₀ h0
    obtain ⟨S₁, hS₁, hne, _⟩ := hne
    have hsub : ({S₀, S₁} : Finset (Fin n → ZMod 2)) ⊆ 𝒮 := by
      intro S hS; rcases Finset.mem_insert.mp hS with rfl | hS
      · exact hS₀
      · rw [Finset.mem_singleton.mp hS]; exact hS₁
    have hpair : ({S₀, S₁} : Finset (Fin n → ZMod 2)).card = 2 :=
      Finset.card_pair hne.symm
    simpa [hpair] using Finset.card_le_card hsub
  | succ d ih =>
    intro 𝒮 w ⟨S₀, hS₀, hw₀⟩ hvan
    have h0 := hvan 0 (by simp [weight_zero])
    simp only [chi_zero_right, mul_one] at h0
    have hne : ∃ S₁ ∈ 𝒮, S₁ ≠ S₀ ∧ w S₁ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsum : ∑ S ∈ 𝒮, w S = w S₀ := by
        rw [Finset.sum_eq_single S₀]
        · intro S hS hne; exact hall S hS hne
        · intro h; exact (h hS₀).elim
      rw [hsum] at h0
      exact hw₀ h0
    obtain ⟨S₁, hS₁, hne01, hw₁⟩ := hne
    have hdiff : ∃ i : Fin n, S₀ i ≠ S₁ i := by
      by_contra hall
      push Not at hall
      exact hne01 (funext fun i => (hall i).symm)
    obtain ⟨i, hi⟩ := hdiff
    let 𝒮₀ := 𝒮.filter fun S => S i = 0
    let 𝒮₁ := 𝒮.filter fun S => S i ≠ 0
    have hcard : 𝒮.card = 𝒮₀.card + 𝒮₁.card := by
      simpa [𝒮₀, 𝒮₁] using (Finset.card_filter_add_card_filter_not (s := 𝒮) (p := fun S => S i = 0)).symm
    have hnz01 : (∃ S ∈ 𝒮₀, w S ≠ 0) ∧ (∃ S ∈ 𝒮₁, w S ≠ 0) := by
      rcases zmod2_eq_zero_or_one (S₀ i) with hS0z | hS01
      · have hS1nz : S₁ i ≠ 0 := fun h => hi (hS0z.trans h.symm)
        exact ⟨⟨S₀, Finset.mem_filter.mpr ⟨hS₀, hS0z⟩, hw₀⟩,
               ⟨S₁, Finset.mem_filter.mpr ⟨hS₁, hS1nz⟩, hw₁⟩⟩
      · have hS1z : S₁ i = 0 := by
          rcases zmod2_eq_zero_or_one (S₁ i) with h | h
          · exact h
          · exact (hi (hS01.trans h.symm)).elim
        have hS0nz : S₀ i ≠ 0 := by rw [hS01]; exact zmod2_one_ne_zero
        exact ⟨⟨S₁, Finset.mem_filter.mpr ⟨hS₁, hS1z⟩, hw₁⟩,
               ⟨S₀, Finset.mem_filter.mpr ⟨hS₀, hS0nz⟩, hw₀⟩⟩
    have hvan_both : ∀ x : Fin n → ZMod 2, weight x ≤ d →
        (∑ S ∈ 𝒮₀, w S * chi K S x = 0) ∧ (∑ S ∈ 𝒮₁, w S * chi K S x = 0) := by
      intro x hx
      have hfx : ∑ S ∈ 𝒮, w S * chi K S x = 0 := hvan x (Nat.le_succ_of_le hx)
      have hfx' : ∑ S ∈ 𝒮, w S * chi K S (x + basisVec i) = 0 :=
        hvan (x + basisVec i) (le_trans (weight_add_basisVec_le x i) (Nat.add_le_add_right hx 1))
      have hsplit1 : ∑ S ∈ 𝒮, w S * chi K S x =
          (∑ S ∈ 𝒮₀, w S * chi K S x) + (∑ S ∈ 𝒮₁, w S * chi K S x) := by
        simpa [𝒮₀, 𝒮₁] using (Finset.sum_filter_add_sum_filter_not 𝒮 (fun S => S i = 0)
          (fun S => w S * chi K S x)).symm
      have hsplit2 : ∑ S ∈ 𝒮, w S * chi K S (x + basisVec i) =
          (∑ S ∈ 𝒮₀, w S * chi K S x) - (∑ S ∈ 𝒮₁, w S * chi K S x) := by
        rw [← Finset.sum_filter_add_sum_filter_not 𝒮 (fun S => S i = 0)
          (fun S => w S * chi K S (x + basisVec i))]
        have hA : ∑ S ∈ 𝒮₀, w S * chi K S (x + basisVec i) = ∑ S ∈ 𝒮₀, w S * chi K S x := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hSi : S i = 0 := (Finset.mem_filter.mp hS).2
          rw [chi_add_right, chi_basisVec, hSi, signBit_zero, mul_one]
        have hB : ∑ S ∈ 𝒮₁, w S * chi K S (x + basisVec i) = -(∑ S ∈ 𝒮₁, w S * chi K S x) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hSi : S i ≠ 0 := (Finset.mem_filter.mp hS).2
          rw [chi_add_right, chi_basisVec]
          simp [signBit, hSi]
        rw [hA, hB, sub_eq_add_neg]
      rw [hsplit1] at hfx
      rw [hsplit2] at hfx'
      have h2f0 : (2 : K) * (∑ S ∈ 𝒮₀, w S * chi K S x) = 0 := by
        calc (2 : K) * (∑ S ∈ 𝒮₀, w S * chi K S x)
            = ((∑ S ∈ 𝒮₀, w S * chi K S x) + (∑ S ∈ 𝒮₁, w S * chi K S x)) +
              ((∑ S ∈ 𝒮₀, w S * chi K S x) - (∑ S ∈ 𝒮₁, w S * chi K S x)) := by ring
          _ = 0 + 0 := by rw [hfx, hfx']
          _ = 0 := by ring
      have hf0 : ∑ S ∈ 𝒮₀, w S * chi K S x = 0 := (mul_eq_zero.mp h2f0).resolve_left h2
      have hf1 : ∑ S ∈ 𝒮₁, w S * chi K S x = 0 := by
        rw [hf0, zero_add] at hfx; exact hfx
      exact ⟨hf0, hf1⟩
    have hc0 := ih 𝒮₀ w hnz01.1 (fun x hx => (hvan_both x hx).1)
    have hc1 := ih 𝒮₁ w hnz01.2 (fun x hx => (hvan_both x hx).2)
    calc 2 ^ (d + 1 + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
      _ ≤ 𝒮₀.card + 𝒮₁.card := Nat.add_le_add hc0 hc1
      _ = 𝒮.card := hcard.symm

/-- **`r = 2` Catalecticant / Hankel Pivot Determinant (`two_mode_hankel_det`):**
For `f(x) = c₁ χ_{S₁}(x) + c₂ χ_{S₂}(x)` with `S₁ ≠ S₂` and `i ∈ S₁ △ S₂` (`S₁ i ≠ S₂ i`),
the `2 × 2` shift-Hankel matrix on `{0, e_i}` has exact determinant `4 * c₁ * c₂`. -/
theorem two_mode_hankel_det {K : Type*} [CommRing K] {n : ℕ}
    (c₁ c₂ : K) (S₁ S₂ : Fin n → ZMod 2) (i : Fin n) (hi : S₁ i ≠ S₂ i) :
    let f : (Fin n → ZMod 2) → K := fun x => c₁ * chi K S₁ x + c₂ * chi K S₂ x
    let H : Matrix (Fin 2) (Fin 2) K :=
      !![f 0, f (basisVec i); f (basisVec i), f (basisVec i + basisVec i)]
    H.det = 4 * c₁ * c₂ := by
  intro f H
  rw [Matrix.det_fin_two_of]
  simp only [f, basisVec_add_self, chi_zero_right, mul_one, chi_basisVec]
  rcases zmod2_eq_zero_or_one (S₁ i) with h1 | h1 <;>
  rcases zmod2_eq_zero_or_one (S₂ i) with h2 | h2
  · exact (hi (h1.trans h2.symm)).elim
  · rw [h1, h2, signBit_zero, signBit_one]; ring
  · rw [h1, h2, signBit_one, signBit_zero]; ring
  · exact (hi (h1.trans h2.symm)).elim

/-! ### Additive-Coherence Uncertainty Law over `ℝ` -/

/-- Exact Walsh character orthogonality sum over `Fin n → ZMod 2` in `ℝ`. -/
lemma sum_chi_real {n : ℕ} (x : Fin n → ZMod 2) :
    ∑ S : Fin n → ZMod 2, chi ℝ S x = if x = 0 then (2 : ℝ) ^ n else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte, chi_zero_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_cast
  · simp only [hx, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    obtain ⟨i, hi⟩ := hex
    let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
      { toFun := fun S => S + basisVec i
        invFun := fun S => S + basisVec i
        left_inv := fun S => by dsimp only; rw [add_assoc, basisVec_add_self, add_zero]
        right_inv := fun S => by dsimp only; rw [add_assoc, basisVec_add_self, add_zero] }
    have hshift : ∑ S : Fin n → ZMod 2, chi ℝ S x =
        ∑ S : Fin n → ZMod 2, chi ℝ (S + basisVec i) x :=
      (Equiv.sum_comp e (fun S => chi ℝ S x)).symm
    have hneg : ∑ S : Fin n → ZMod 2, chi ℝ (S + basisVec i) x =
        -(∑ S : Fin n → ZMod 2, chi ℝ S x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [chi_add_left]
      have hbi : chi ℝ (basisVec i) x = -1 := by
        have hcomm : chi ℝ (basisVec i) x = chi ℝ x (basisVec i) := by
          unfold chi dot2; congr 1
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [hcomm, chi_basisVec]
        simp [signBit, hi]
      rw [hbi, mul_neg_one]
    linarith

/-- Sumset `U ⊕ U = { u + v | u, v ∈ U }` in `Fin n → ZMod 2`. -/
def sumset {n : ℕ} (U : Finset (Fin n → ZMod 2)) : Finset (Fin n → ZMod 2) :=
  (U ×ˢ U).image (fun p => p.1 + p.2)

/-- Representation count `r_U(z) = |{(u, v) ∈ U × U | u + v = z}|`. -/
def repCount {n : ℕ} (U : Finset (Fin n → ZMod 2)) (z : Fin n → ZMod 2) : ℕ :=
  ((U ×ˢ U).filter fun p => p.1 + p.2 = z).card

/-- Unnormalized Walsh transform of the indicator `1_U`: `ĥ_U(S) = ∑_{u ∈ U} χ_S(u)`. -/
def walshInd {n : ℕ} (U : Finset (Fin n → ZMod 2)) (S : Fin n → ZMod 2) : ℝ :=
  ∑ u ∈ U, chi ℝ S u

lemma walshInd_zero {n : ℕ} (U : Finset (Fin n → ZMod 2)) :
    walshInd U 0 = (U.card : ℝ) := by
  simp [walshInd, chi_zero_left]

lemma parseval_L2_walshInd {n : ℕ} (U : Finset (Fin n → ZMod 2)) :
    ∑ S : Fin n → ZMod 2, (walshInd U S) ^ 2 = (2 : ℝ) ^ n * (U.card : ℝ) := by
  have hexp : ∀ S : Fin n → ZMod 2,
      (walshInd U S) ^ 2 = ∑ u ∈ U, ∑ v ∈ U, chi ℝ S (u + v) := by
    intro S
    rw [sq, walshInd, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => (chi_add_right ℝ S u v).symm
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ u ∈ U, ∑ S : Fin n → ZMod 2, ∑ v ∈ U, chi ℝ S (u + v) = (2 : ℝ) ^ n := by
    intro u hu
    rw [Finset.sum_comm]
    simp_rw [sum_chi_real]
    rw [Finset.sum_eq_single u]
    · have hzz : u + u = 0 := funext fun j => zmod2_add_self (u j)
      simp [hzz]
    · intro v _ hne
      have hnz : u + v ≠ 0 := by
        intro h0
        apply hne
        funext j
        exact ((zmod2_add_eq_zero_iff (u j) (v j)).mp (congrFun h0 j)).symm
      simp [hnz]
    · intro h; exact (h hu).elim
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma parseval_L4_additive_energy {n : ℕ} (U : Finset (Fin n → ZMod 2)) :
    ∑ S : Fin n → ZMod 2, (walshInd U S) ^ 4 =
      (2 : ℝ) ^ n * ∑ z ∈ sumset U, ((repCount U z : ℝ) ^ 2) := by
  have hpow4 : ∀ S : Fin n → ZMod 2,
      (walshInd U S) ^ 4 =
        ∑ p ∈ U ×ˢ U, ∑ q ∈ U ×ˢ U, chi ℝ S (p.1 + p.2 + (q.1 + q.2)) := by
    intro S
    have hsq : (walshInd U S) ^ 2 = ∑ p ∈ U ×ˢ U, chi ℝ S (p.1 + p.2) := by
      rw [sq, walshInd, Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => (chi_add_right ℝ S u v).symm
    calc (walshInd U S) ^ 4 = (walshInd U S) ^ 2 * (walshInd U S) ^ 2 := by ring
      _ = (∑ p ∈ U ×ˢ U, chi ℝ S (p.1 + p.2)) * (∑ q ∈ U ×ˢ U, chi ℝ S (q.1 + q.2)) := by rw [hsq]
      _ = ∑ p ∈ U ×ˢ U, ∑ q ∈ U ×ˢ U, chi ℝ S (p.1 + p.2 + (q.1 + q.2)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => (chi_add_right ℝ S _ _).symm
  simp_rw [hpow4]
  rw [Finset.sum_comm]
  have hswap2 :
      ∑ p ∈ U ×ˢ U, ∑ S : Fin n → ZMod 2, ∑ q ∈ U ×ˢ U, chi ℝ S (p.1 + p.2 + (q.1 + q.2)) =
      ∑ p ∈ U ×ˢ U, ∑ q ∈ U ×ˢ U, if p.1 + p.2 = q.1 + q.2 then (2 : ℝ) ^ n else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [sum_chi_real]
    have hiff : p.1 + p.2 + (q.1 + q.2) = 0 ↔ p.1 + p.2 = q.1 + q.2 := by
      constructor
      · intro h0
        funext j
        exact (zmod2_add_eq_zero_iff ((p.1 + p.2) j) ((q.1 + q.2) j)).mp (congrFun h0 j)
      · intro heq
        rw [heq]
        exact funext fun j => zmod2_add_self ((q.1 + q.2) j)
    by_cases h : p.1 + p.2 = q.1 + q.2
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  rw [hswap2]
  have hfib :
      ∑ p ∈ U ×ˢ U, ∑ q ∈ U ×ˢ U, (if p.1 + p.2 = q.1 + q.2 then (2 : ℝ) ^ n else 0) =
      (2 : ℝ) ^ n * ∑ p ∈ U ×ˢ U, (repCount U (p.1 + p.2) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter]
    have hfilt : ((U ×ˢ U).filter fun q => p.1 + p.2 = q.1 + q.2) =
        ((U ×ˢ U).filter fun q => q.1 + q.2 = p.1 + p.2) := by
      ext q; simp [eq_comm]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  rw [hfib]
  congr 1
  have hgroup := Finset.sum_fiberwise_of_maps_to (s := U ×ˢ U) (t := sumset U)
    (g := fun p => p.1 + p.2) (f := fun p => (repCount U (p.1 + p.2) : ℝ))
    (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  rw [← hgroup]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hconst : ∑ p ∈ (U ×ˢ U).filter (fun p => p.1 + p.2 = z), (repCount U (p.1 + p.2) : ℝ) =
      ∑ _p ∈ (U ×ˢ U).filter (fun p => p.1 + p.2 = z), (repCount U z : ℝ) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  change (repCount U z : ℝ) * (repCount U z : ℝ) = (repCount U z : ℝ) ^ 2
  ring

lemma sum_repCount {n : ℕ} (U : Finset (Fin n → ZMod 2)) :
    ∑ z ∈ sumset U, (repCount U z : ℝ) = (U.card : ℝ) ^ 2 := by
  have hgroup := Finset.sum_fiberwise_of_maps_to (s := U ×ˢ U) (t := sumset U)
    (g := fun p => p.1 + p.2) (f := fun _ => (1 : ℝ))
    (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have hlhs : ∑ z ∈ sumset U, (repCount U z : ℝ) =
      ∑ z ∈ sumset U, ∑ _p ∈ (U ×ˢ U).filter (fun p => p.1 + p.2 = z), (1 : ℝ) := by
    refine Finset.sum_congr rfl fun z _ => by simp [repCount]
  rw [hlhs, hgroup, Finset.sum_const, Finset.card_product, nsmul_eq_mul, mul_one, Nat.cast_mul, sq]

/-- **Additive-Coherence Uncertainty Law (`additive_coherence_uncertainty`):**
For any nonempty `U ⊆ (Fin n → ZMod 2)` with Walsh coherence
`ε ≥ max_{S ≠ 0} |(1/|U|) ∑_{u ∈ U} χ_S(u)|`,
`|U|² ≤ |U ⊕ U| · (ε² |U| + (1 - ε²) |U|² / 2^n)`. -/
theorem additive_coherence_uncertainty {n : ℕ}
    (U : Finset (Fin n → ZMod 2)) (hU : U.Nonempty) (ε : ℝ)
    (hcoh : ∀ S : Fin n → ZMod 2, S ≠ 0 → |(U.card : ℝ)⁻¹ * ∑ u ∈ U, chi ℝ S u| ≤ ε) :
    ((U.card : ℝ) ^ 2) ≤
      (sumset U).card * (ε ^ 2 * (U.card : ℝ) + (1 - ε ^ 2) * (U.card : ℝ) ^ 2 / (2 : ℝ) ^ n) := by
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  -- Step 1: Cauchy-Schwarz on sumset U
  have hcs : ((U.card : ℝ) ^ 2) ^ 2 ≤
      ((sumset U).card : ℝ) * ∑ z ∈ sumset U, (repCount U z : ℝ) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (sumset U) (fun _ => (1 : ℝ)) (fun z => (repCount U z : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    rwa [sum_repCount] at h1
  -- Step 2: Bound ∑_{S ≠ 0} walshInd(S)^2
  have hL2 : ∑ S ∈ (Finset.univ : Finset (Fin n → ZMod 2)).erase 0, (walshInd U S) ^ 2 =
      (2 : ℝ) ^ n * (U.card : ℝ) - (U.card : ℝ) ^ 2 := by
    have hadd := Finset.add_sum_erase Finset.univ (fun S => (walshInd U S) ^ 2) (Finset.mem_univ 0)
    rw [walshInd_zero, parseval_L2_walshInd] at hadd
    linarith
  -- Step 3: Bound ∑_{S ≠ 0} walshInd(S)^4 ≤ (ε |U|)^2 ∑_{S ≠ 0} walshInd(S)^2
  have hL4_nz : ∑ S ∈ (Finset.univ : Finset (Fin n → ZMod 2)).erase 0, (walshInd U S) ^ 4 ≤
      ε ^ 2 * (U.card : ℝ) ^ 2 *
        ∑ S ∈ (Finset.univ : Finset (Fin n → ZMod 2)).erase 0, (walshInd U S) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    have hSne : S ≠ 0 := (Finset.mem_erase.mp hS).1
    have hc := hcoh S hSne
    have hbound : |walshInd U S| ≤ ε * (U.card : ℝ) := by
      have h1 : (U.card : ℝ)⁻¹ * |walshInd U S| ≤ ε := by
        have hpos_inv : 0 < (U.card : ℝ)⁻¹ := inv_pos.mpr hUpos
        simpa [walshInd, abs_mul, abs_of_pos hpos_inv] using hc
      calc |walshInd U S| = (U.card : ℝ) * ((U.card : ℝ)⁻¹ * |walshInd U S|) := by
              field_simp
        _ ≤ (U.card : ℝ) * ε := mul_le_mul_of_nonneg_left h1 (le_of_lt hUpos)
        _ = ε * (U.card : ℝ) := mul_comm _ _
    have hsq : (walshInd U S) ^ 2 ≤ ε ^ 2 * (U.card : ℝ) ^ 2 := by
      have habs : |walshInd U S| ^ 2 ≤ (ε * (U.card : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hbound 2
      rw [sq_abs, mul_pow] at habs
      exact habs
    have hpow : (walshInd U S) ^ 4 = (walshInd U S) ^ 2 * (walshInd U S) ^ 2 := by ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  -- Step 4: Combine with L4 Parseval identity
  have hL4_all : ∑ S : Fin n → ZMod 2, (walshInd U S) ^ 4 ≤
      (U.card : ℝ) ^ 4 + ε ^ 2 * (U.card : ℝ) ^ 2 * ((2 : ℝ) ^ n * (U.card : ℝ) - (U.card : ℝ) ^ 2) := by
    rw [← Finset.add_sum_erase Finset.univ (fun S => (walshInd U S) ^ 4) (Finset.mem_univ 0),
      walshInd_zero, ← hL2]
    linarith
  rw [parseval_L4_additive_energy] at hL4_all
  have henergy : ∑ z ∈ sumset U, (repCount U z : ℝ) ^ 2 ≤
      (U.card : ℝ) ^ 2 * (ε ^ 2 * (U.card : ℝ) + (1 - ε ^ 2) * (U.card : ℝ) ^ 2 / (2 : ℝ) ^ n) := by
    have hmul : (2 : ℝ) ^ n * ∑ z ∈ sumset U, (repCount U z : ℝ) ^ 2 ≤
        (2 : ℝ) ^ n * ((U.card : ℝ) ^ 2 *
          (ε ^ 2 * (U.card : ℝ) + (1 - ε ^ 2) * (U.card : ℝ) ^ 2 / (2 : ℝ) ^ n)) := by
      have hrhs : (2 : ℝ) ^ n * ((U.card : ℝ) ^ 2 *
          (ε ^ 2 * (U.card : ℝ) + (1 - ε ^ 2) * (U.card : ℝ) ^ 2 / (2 : ℝ) ^ n)) =
          (U.card : ℝ) ^ 4 + ε ^ 2 * (U.card : ℝ) ^ 2 * ((2 : ℝ) ^ n * (U.card : ℝ) - (U.card : ℝ) ^ 2) := by
        field_simp
        ring
      rw [hrhs]
      exact hL4_all
    exact le_of_mul_le_mul_left hmul h2pos
  have hcomb : ((U.card : ℝ) ^ 2) ^ 2 ≤
      (U.card : ℝ) ^ 2 * ((sumset U).card *
        (ε ^ 2 * (U.card : ℝ) + (1 - ε ^ 2) * (U.card : ℝ) ^ 2 / (2 : ℝ) ^ n)) := by
    have hnn : (0 : ℝ) ≤ (sumset U).card := Nat.cast_nonneg _
    have hstep := le_trans hcs (mul_le_mul_of_nonneg_left henergy hnn)
    linarith
  have hU2pos : (0 : ℝ) < (U.card : ℝ) ^ 2 := sq_pos_of_pos hUpos
  nlinarith

/-- Division form of the Additive-Coherence Uncertainty Law:
`|U| / (ε² + (1 - ε²) |U| / 2^n) ≤ |U ⊕ U|`. -/
theorem additive_coherence_uncertainty_div {n : ℕ}
    (U : Finset (Fin n → ZMod 2)) (hU : U.Nonempty) (ε : ℝ)
    (hcoh : ∀ S : Fin n → ZMod 2, S ≠ 0 → |(U.card : ℝ)⁻¹ * ∑ u ∈ U, chi ℝ S u| ≤ ε) :
    (U.card : ℝ) / (ε ^ 2 + (1 - ε ^ 2) * (U.card : ℝ) / (2 : ℝ) ^ n) ≤ (sumset U).card := by
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hle2n : (U.card : ℝ) ≤ (2 : ℝ) ^ n := by
    have hnat : U.card ≤ Fintype.card (Fin n → ZMod 2) := Finset.card_le_univ U
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hnat
    exact_mod_cast hnat
  have hdenom_pos : 0 < ε ^ 2 + (1 - ε ^ 2) * (U.card : ℝ) / (2 : ℝ) ^ n := by
    have h1 : ε ^ 2 + (1 - ε ^ 2) * (U.card : ℝ) / (2 : ℝ) ^ n =
        ε ^ 2 * (1 - (U.card : ℝ) / (2 : ℝ) ^ n) + (U.card : ℝ) / (2 : ℝ) ^ n := by ring
    rw [h1]
    have hfrac : (U.card : ℝ) / (2 : ℝ) ^ n ≤ 1 := (div_le_one h2pos).mpr hle2n
    have hterm1 : 0 ≤ ε ^ 2 * (1 - (U.card : ℝ) / (2 : ℝ) ^ n) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have hterm2 : 0 < (U.card : ℝ) / (2 : ℝ) ^ n := div_pos hUpos h2pos
    linarith
  rw [div_le_iff₀ hdenom_pos]
  have hprod := additive_coherence_uncertainty U hU ε hcoh
  have hfactor : ε ^ 2 * (U.card : ℝ) + (1 - ε ^ 2) * (U.card : ℝ) ^ 2 / (2 : ℝ) ^ n =
      (U.card : ℝ) * (ε ^ 2 + (1 - ε ^ 2) * (U.card : ℝ) / (2 : ℝ) ^ n) := by ring
  rw [hfactor] at hprod
  nlinarith

end BooleanWalsh

/-! ============================================================================
## Axiom Verification Receipts (`#print axioms`)
============================================================================ -/

#print axioms erasure_full_span_iff_injective_eval
#print axioms polymatroid_erasure_necessity
#print axioms polymatroid_dual_cert
#print axioms polymatroid_erasure_dual
#print axioms bank_erasure_cert_30
#print axioms bank_erasure_cert_34
#print axioms bank_erasure_cert_44
#print axioms non_uncrossing_fractional_gap_8
#print axioms non_uncrossing_integral_packing_le_7
#print axioms complementary_projector_eq_one
#print axioms gale_submatrix_identity
#print axioms gale_spectral_correspondence
#print axioms gale_sigma_min_eq
#print axioms ball_sparsity_lower_bound
#print axioms two_mode_hankel_det
#print axioms additive_coherence_uncertainty
#print axioms additive_coherence_uncertainty_div

end Superposition
end Gnomon
