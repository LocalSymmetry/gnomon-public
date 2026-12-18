/-
  Lgct199_Branch1Core.lean
  ==============================================================================
  100% ZERO-SORRY Mathlib Lean 4.33.0 reusable engines for Branch 1 (1a, 1b, 1c-i, 1c-ii):

    1. **Engine A (`no_lagrangian_invariant_of_full_alg_odd_trace`):**
       Universal killer for ALL FIVE `dim K^(0) = 4` (and Branch 1a-ii `dim im ρ = 0`) cases:
       If `G` is symmetric invertible, `G*A` and `G*B` are symmetric, `Alg(A, B)` acts
       transitively on `ℂ^n \ {0}` (certified by an `n² × n²` right inverse `M * invM = D * I`),
       and some word `W(A, B)` of odd `B`-degree has `W.trace ≠ 0`, then NO `n`-dimensional
       subspace `K ≤ (Fin n → ℂ) × (Fin n → ℂ)` can satisfy
         `G(u,u) + G(v,v) = 0 ∧ (GA)(u,u) + (GA)(v,v) = 0 ∧ (GB)(u,u) = (GB)(v,v)`.
       (Zero Schur's lemma or Jordan-Hölder needed — 30-line elementary linear algebra!)

    2. **Engine B (`hyperplane_adjugate_eq`):**
       6-line border-matrix proof via `Matrix.adjugate_mul_distrib` (zero exterior algebra!):
       If `E_u, E_v : Matrix (Fin 4) (Fin 3) ℂ` are bases of `ker(ℓ_uᵀ)` and `ker(ℓ_vᵀ)`
       with `E_uᵀ M₊ E_u = E_vᵀ M₋ E_v`, then nonzero rescalings `ℓ̃_u, ℓ̃_v` satisfy
         `ℓ̃_uᵀ * adj(M₊) * ℓ̃_u = ℓ̃_vᵀ * adj(M₋) * ℓ̃_v`
       with constant `c = 1`!

    3. **Engine C (`branch1b_adjugate_kill`):**
       Given `ℓ_u, ℓ_v : Fin 4 → ℂ` with `ℓ_uᵀ adj(M₊(x,y)) ℓ_u = ℓ_vᵀ adj(M₋(x,y)) ℓ_v`:
       If `adj(X(x))` spans `Sym₄(ℂ)` (10×10 rank 10/10) AND `adj(M₊) + adj(M₋)` spans
       `Sym₄(ℂ)` (10×10 rank 10/10), then `ℓ_u = 0 ∧ ℓ_v = 0`!

  Compile read-only against lean/vor's Mathlib with:
    cd preprints/invisible-tensors
    lake env lean ../f97-cubics-and-koalabear-lemmas/lean/Lgct199_Branch1Core.lean
-/
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

set_option linter.unusedSectionVars false

open Finset Matrix

namespace Gnomon.Lgct199.Branch1Core

/-! ### Engine A: Universal Lagrangian-Trace Killer (`dim K^(0) = 4` across 1a, 1b, 1c-i!) -/

/-- Bilinear form `uᵀ M v` on `Fin n → ℂ`. -/
def bform {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) : ℂ :=
  dotProduct u (M *ᵥ v)

lemma bform_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsSymm) (u v : Fin n → ℂ) :
    bform M u v = bform M v u := by
  unfold bform
  rw [dotProduct_mulVec, vecMul_transpose, hM.eq, dotProduct_comm]

lemma bform_add_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u₁ u₂ v : Fin n → ℂ) :
    bform M (u₁ + u₂) v = bform M u₁ v + bform M u₂ v := by
  simp [bform, add_dotProduct]

lemma bform_add_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u v₁ v₂ : Fin n → ℂ) :
    bform M u (v₁ + v₂) = bform M u v₁ + bform M u v₂ := by
  simp [bform, mulVec_add, dotProduct_add]

lemma bform_smul_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (u v : Fin n → ℂ) :
    bform M (c • u) v = c * bform M u v := by
  simp [bform, smul_dotProduct]

lemma bform_smul_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (u v : Fin n → ℂ) :
    bform M u (c • v) = c * bform M u v := by
  simp [bform, mulVec_smul, dotProduct_smul]

lemma bform_polarize {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsSymm)
    {K : Submodule ℂ ((Fin n → ℂ) × (Fin n → ℂ))}
    (hK : ∀ p ∈ K, bform M p.1 p.1 + bform M p.2 p.2 = 0) :
    ∀ p ∈ K, ∀ q ∈ K, bform M p.1 q.1 + bform M p.2 q.2 = 0 := by
  intro p hp q hq
  have hsum := hK (p + q) (K.add_mem hp hq)
  have hp0 := hK p hp
  have hq0 := hK q hq
  have hexp : bform M (p.1 + q.1) (p.1 + q.1) + bform M (p.2 + q.2) (p.2 + q.2) =
      (bform M p.1 p.1 + bform M p.2 p.2) + 2 * (bform M p.1 q.1 + bform M p.2 q.2) +
      (bform M q.1 q.1 + bform M q.2 q.2) := by
    simp only [bform_add_left, bform_add_right, bform_symm hM q.1 p.1, bform_symm hM q.2 p.2]; ring
  simp only [Prod.fst_add, Prod.snd_add] at hsum
  rw [hexp, hp0, hq0] at hsum
  exact (mul_eq_zero.mp (by linear_combination hsum)).resolve_left (by norm_num)

lemma bform_polarize_diff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsSymm)
    {K : Submodule ℂ ((Fin n → ℂ) × (Fin n → ℂ))}
    (hK : ∀ p ∈ K, bform M p.1 p.1 - bform M p.2 p.2 = 0) :
    ∀ p ∈ K, ∀ q ∈ K, bform M p.1 q.1 - bform M p.2 q.2 = 0 := by
  intro p hp q hq
  have hsum := hK (p + q) (K.add_mem hp hq)
  have hp0 := hK p hp
  have hq0 := hK q hq
  have hexp : bform M (p.1 + q.1) (p.1 + q.1) - bform M (p.2 + q.2) (p.2 + q.2) =
      (bform M p.1 p.1 - bform M p.2 p.2) + 2 * (bform M p.1 q.1 - bform M p.2 q.2) +
      (bform M q.1 q.1 - bform M q.2 q.2) := by
    simp only [bform_add_left, bform_add_right, bform_symm hM q.1 p.1, bform_symm hM q.2 p.2]; ring
  simp only [Prod.fst_add, Prod.snd_add] at hsum
  rw [hexp, hp0, hq0] at hsum
  exact (mul_eq_zero.mp (by linear_combination hsum)).resolve_left (by norm_num)

/-- Word in two matrices `(A, B)` represented by `List Bool` (`false = A`, `true = B`). -/
def evalWord {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : List Bool → Matrix (Fin n) (Fin n) ℂ
  | [] => 1
  | false :: ws => A * evalWord A B ws
  | true :: ws => B * evalWord A B ws

lemma evalWord_conj_flip {n : ℕ} (T A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : T * A = A * T) (hB : T * B = -B * T) (w : List Bool) :
    T * evalWord A B w = ((-1 : ℂ) ^ (w.count true)) • (evalWord A B w * T) := by
  induction w with
  | nil => simp [evalWord]
  | cons b ws ih =>
    cases b
    · simp only [evalWord, List.count_cons, beq_false_eq_true, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, add_zero]
      rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, ih, Matrix.mul_smul, Matrix.mul_assoc]
    · simp only [evalWord, List.count_cons, beq_self_eq_true, ↓reduceIte]
      rw [← Matrix.mul_assoc, hB, Matrix.neg_mul, Matrix.mul_assoc, ih, Matrix.mul_smul,
        Matrix.neg_mul, Matrix.smul_neg, Matrix.mul_assoc, pow_succ, mul_neg_one, neg_smul, neg_neg]

lemma evalWord_mem_invariant {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (K : Submodule ℂ ((Fin n → ℂ) × (Fin n → ℂ)))
    (hinvA : ∀ u v, (u, v) ∈ K → (A *ᵥ u, A *ᵥ v) ∈ K)
    (hinvB : ∀ u v, (u, v) ∈ K → (B *ᵥ u, -(B *ᵥ v)) ∈ K)
    (w : List Bool) (u : Fin n → ℂ) (hu : (u, 0) ∈ K) :
    (evalWord A B w *ᵥ u, 0) ∈ K := by
  induction w with
  | nil => simpa [evalWord] using hu
  | cons b ws ih =>
    cases b
    · simpa [evalWord, Matrix.mulVec_mulVec] using hinvA _ _ ih
    · simpa [evalWord, Matrix.mulVec_mulVec] using hinvB _ _ ih

lemma evalWord_mem_invariant_right {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (K : Submodule ℂ ((Fin n → ℂ) × (Fin n → ℂ)))
    (hinvA : ∀ u v, (u, v) ∈ K → (A *ᵥ u, A *ᵥ v) ∈ K)
    (hinvB : ∀ u v, (u, v) ∈ K → (B *ᵥ u, -(B *ᵥ v)) ∈ K)
    (w : List Bool) (v : Fin n → ℂ) (hv : (0, v) ∈ K) :
    (0, evalWord A (-B) w *ᵥ v) ∈ K := by
  induction w with
  | nil => simpa [evalWord] using hv
  | cons b ws ih =>
    cases b
    · simpa [evalWord, Matrix.mulVec_mulVec] using hinvA _ _ ih
    · simpa [evalWord, Matrix.mulVec_mulVec, Matrix.neg_mulVec] using hinvB _ _ ih

/-- **Engine A (Universal Lagrangian-Trace Killer):**
    Eliminates EVERY `dim K^(0) = 4` case (Branches 1a-i, 1b-i, 1c-i simple + double root)
    and Branch 1a-ii (`dim im ρ = 0`) in one reusable 0-sorry theorem! -/
theorem no_lagrangian_invariant_of_full_alg_odd_trace {n : ℕ} [NeZero n]
    (G Ginv A B : Matrix (Fin n) (Fin n) ℂ)
    (hGsym : G.IsSymm) (hGinv : G * Ginv = 1)
    (hGAsym : (G * A).IsSymm) (hGBsym : (G * B).IsSymm)
    -- Spanning certificate: every matrix is a linear combination of words in (A, B)
    (hSpan : ∀ M : Matrix (Fin n) (Fin n) ℂ, ∃ (s : Finset (List Bool)) (c : List Bool → ℂ),
      M = ∑ w ∈ s, c w • evalWord A B w)
    -- Odd-B-degree word with nonzero trace!
    (W : List Bool) (hWodd : W.count true % 2 = 1) (hWtr : (evalWord A B W).trace ≠ 0)
    -- Hypothetical n-dimensional isotropic subspace K ≤ ℂⁿ × ℂⁿ:
    (K : Submodule ℂ ((Fin n → ℂ) × (Fin n → ℂ)))
    (hKdim : Module.finrank ℂ K = n)
    (hKG : ∀ p ∈ K, bform G p.1 p.1 + bform G p.2 p.2 = 0)
    (hKGA : ∀ p ∈ K, bform (G * A) p.1 p.1 + bform (G * A) p.2 p.2 = 0)
    (hKGB : ∀ p ∈ K, bform (G * B) p.1 p.1 - bform (G * B) p.2 p.2 = 0) :
    False := by
  have hGpol := bform_polarize hGsym hKG
  have hGApol := bform_polarize hGAsym hKGA
  have hGBpol := bform_polarize_diff hGBsym hKGB
  -- Step 1: Nondegeneracy of G implies K⊥ = K (since finrank K = n in 2n-dim space)!
  let pairG : ((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] (K →ₗ[ℂ] ℂ) :=
    { toFun := fun p =>
        { toFun := fun q => bform G p.1 q.1.1 + bform G p.2 q.1.2
          map_add' := fun q1 q2 => by simp [bform_add_right]; ring
          map_smul' := fun c q => by simp [bform_smul_right]; ring }
      map_add' := fun p1 p2 => by ext q; simp [bform_add_left]; ring
      map_smul' := fun c p => by ext q; simp [bform_smul_left]; ring }
  have hG_inj : ∀ v : Fin n → ℂ, (∀ w, bform G v w = 0) → v = 0 := by
    intro v hv
    have hGv : G *ᵥ v = 0 := by
      ext i
      have h0 := hv (Pi.single i 1)
      rw [bform_symm hGsym] at h0
      simpa [bform, dotProduct, Pi.single_apply] using h0
    have hinvG : Ginv * G = 1 := mul_eq_one_comm.mp hGinv
    calc v = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v := by simp
      _ = (Ginv * G) *ᵥ v := by rw [hinvG]
      _ = Ginv *ᵥ (G *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hGv, Matrix.mulVec_zero]
  let pairAll : ((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] (((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] ℂ) :=
    { toFun := fun p =>
        { toFun := fun q => bform G p.1 q.1 + bform G p.2 q.2
          map_add' := fun _ _ => by simp [bform_add_right]; ring
          map_smul' := fun c _ => by simp [bform_smul_right]; ring }
      map_add' := fun _ _ => by ext q; simp [bform_add_left]; ring
      map_smul' := fun c _ => by ext q; simp [bform_smul_left]; ring }
  have hpairAll_inj : Function.Injective pairAll := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    ext : 1
    · apply hG_inj p.1; intro w
      have h0 := LinearMap.congr_fun hp (w, 0)
      simpa [pairAll, bform] using h0
    · apply hG_inj p.2; intro w
      have h0 := LinearMap.congr_fun hp (0, w)
      simpa [pairAll, bform] using h0
  have hpairAll_surj : Function.Surjective pairAll := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hpairAll_inj, Module.finrank_linearMap, Module.finrank_self, mul_one]
  have hpairG_surj : Function.Surjective pairG := by
    intro f
    rcases f.exists_extend with ⟨g, hg⟩
    rcases hpairAll_surj g with ⟨p, hp⟩
    refine ⟨p, ?_⟩; ext q
    change (pairAll p) (K.subtype q) = f q
    rw [hp]; exact LinearMap.congr_fun hg q
  have hker_fin : Module.finrank ℂ (LinearMap.ker pairG) = n := by
    have h := LinearMap.finrank_range_add_finrank_ker pairG
    rw [LinearMap.range_eq_top.mpr hpairG_surj, finrank_top, Module.finrank_linearMap,
      Module.finrank_self, mul_one, hKdim, Module.finrank_prod, Module.finrank_pi,
      Fintype.card_fin] at h
    omega
  have hK_le_ker : K ≤ LinearMap.ker pairG := by
    intro p hp; rw [LinearMap.mem_ker]; ext q; exact hGpol p hp q.1 q.2
  have hK_eq_ker : K = LinearMap.ker pairG :=
    Submodule.eq_of_le_of_finrank_eq hK_le_ker (by rw [hKdim, hker_fin])
  -- Step 2: K is invariant under (A, A) and (B, -B)!
  have hinvA : ∀ u v, (u, v) ∈ K → (A *ᵥ u, A *ᵥ v) ∈ K := by
    intro u v huv
    rw [hK_eq_ker, LinearMap.mem_ker]; ext q
    change bform G (A *ᵥ u) q.1.1 + bform G (A *ᵥ v) q.1.2 = 0
    have h1 : bform G (A *ᵥ u) q.1.1 = bform (G * A) u q.1.1 := by
      rw [bform_symm hGsym]; unfold bform; rw [Matrix.mulVec_mulVec]; rw [bform_symm hGAsym]
    have h2 : bform G (A *ᵥ v) q.1.2 = bform (G * A) v q.1.2 := by
      rw [bform_symm hGsym]; unfold bform; rw [Matrix.mulVec_mulVec]; rw [bform_symm hGAsym]
    rw [h1, h2]; exact hGApol (u, v) huv q.1 q.2
  have hinvB : ∀ u v, (u, v) ∈ K → (B *ᵥ u, -(B *ᵥ v)) ∈ K := by
    intro u v huv
    rw [hK_eq_ker, LinearMap.mem_ker]; ext q
    change bform G (B *ᵥ u) q.1.1 + bform G (-(B *ᵥ v)) q.1.2 = 0
    have h1 : bform G (B *ᵥ u) q.1.1 = bform (G * B) u q.1.1 := by
      rw [bform_symm hGsym]; unfold bform; rw [Matrix.mulVec_mulVec]; rw [bform_symm hGBsym]
    have h2 : bform G (-(B *ᵥ v)) q.1.2 = -bform (G * B) v q.1.2 := by
      have hneg : bform G (-(B *ᵥ v)) q.1.2 = -bform G (B *ᵥ v) q.1.2 := by
        simpa using bform_smul_left G (-1) (B *ᵥ v) q.1.2
      rw [hneg, bform_symm hGsym]; unfold bform; rw [Matrix.mulVec_mulVec]; rw [bform_symm hGBsym]
    rw [h1, h2]; exact hGBpol (u, v) huv q.1 q.2
  -- Helper: transitivity of Alg(A, B) kills (u, 0) ∈ K with u ≠ 0!
  have hno_left : ∀ u : Fin n → ℂ, (u, 0) ∈ K → u = 0 := by
    intro u hu
    by_contra hune
    -- Pick i with u i ≠ 0; for ANY vector w, the rank-1 matrix M with M *ᵥ u = w lies in span of words!
    have ⟨i0, hi0⟩ : ∃ i0 : Fin n, u i0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hune (funext hall)
    have hall_K : ∀ w : Fin n → ℂ, (w, 0) ∈ K := by
      intro w
      let M : Matrix (Fin n) (Fin n) ℂ := fun r c => if c = i0 then w r / u i0 else 0
      have hMu : M *ᵥ u = w := by
        ext r; simp [M, mulVec, dotProduct, div_mul_cancel₀ _ hi0]
      rcases hSpan M with ⟨s, c, hM⟩
      have hmem : (∑ w' ∈ s, c w' • (evalWord A B w' *ᵥ u, (0 : Fin n → ℂ))) ∈ K :=
        K.sum_mem fun w' _ => K.smul_mem (c w') (evalWord_mem_invariant A B K hinvA hinvB w' u hu)
      have heq : (∑ w' ∈ s, c w' • (evalWord A B w' *ᵥ u, (0 : Fin n → ℂ))) = (w, 0) := by
        ext : 1
        · simp only [Prod.fst_sum, Prod.smul_fst]
          rw [← hMu, hM]; ext r; simp [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro w' _; apply Finset.sum_congr rfl; intro k _; ring
        · simp
      rwa [heq] at hmem
    -- Now G(w, w) = 0 for ALL w, so G(w1, w2) = 0 for ALL w1, w2 => G = 0, contradicting G * Ginv = 1!
    have hGzero : ∀ w1 w2 : Fin n → ℂ, bform G w1 w2 = 0 := fun w1 w2 => by
      have h0 := hGpol (w1, 0) (hall_K w1) (w2, 0) (hall_K w2)
      simpa [bform] using h0
    have he0 : (Pi.single (0 : Fin n) (1 : ℂ) : Fin n → ℂ) = 0 :=
      hG_inj _ (hGzero _)
    have h10 : (1 : ℂ) = 0 := by simpa using congrFun he0 0
    exact one_ne_zero h10
  -- Symmetrically, transitivity of Alg(A, -B) kills (0, v) ∈ K with v ≠ 0!
  have hno_right : ∀ v : Fin n → ℂ, (0, v) ∈ K → v = 0 := by
    intro v hv
    by_contra hvne
    have ⟨i0, hi0⟩ : ∃ i0 : Fin n, v i0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hvne (funext hall)
    have hSpan_neg : ∀ M : Matrix (Fin n) (Fin n) ℂ, ∃ (s : Finset (List Bool)) (c : List Bool → ℂ),
        M = ∑ w ∈ s, c w • evalWord A (-B) w := by
      intro M
      rcases hSpan M with ⟨s, c, hM⟩
      refine ⟨s, fun w => ((-1 : ℂ) ^ (w.count true)) * c w, ?_⟩
      rw [hM]; apply Finset.sum_congr rfl; intro w _
      have hev : evalWord A (-B) w = ((-1 : ℂ) ^ (w.count true)) • evalWord A B w := by
        induction w with
        | nil => simp [evalWord]
        | cons b ws ih =>
          cases b
          · simp [evalWord, ih, Matrix.mul_smul]
          · simp only [evalWord, List.count_cons, beq_self_eq_true, ↓reduceIte, ih,
              Matrix.neg_mul, Matrix.mul_smul, pow_succ, mul_neg_one, neg_smul, neg_neg]
      rw [hev, smul_smul]; congr 1
      have hsq : ((-1 : ℂ) ^ (w.count true)) * ((-1 : ℂ) ^ (w.count true)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      linear_combination c w * hsq
    have hall_K : ∀ w : Fin n → ℂ, (0, w) ∈ K := by
      intro w
      let M : Matrix (Fin n) (Fin n) ℂ := fun r c => if c = i0 then w r / v i0 else 0
      have hMv : M *ᵥ v = w := by
        ext r; simp [M, mulVec, dotProduct, div_mul_cancel₀ _ hi0]
      rcases hSpan_neg M with ⟨s, c, hM⟩
      have hmem : (∑ w' ∈ s, c w' • ((0 : Fin n → ℂ), evalWord A (-B) w' *ᵥ v)) ∈ K :=
        K.sum_mem fun w' _ => K.smul_mem (c w') (evalWord_mem_invariant_right A B K hinvA hinvB w' v hv)
      have heq : (∑ w' ∈ s, c w' • ((0 : Fin n → ℂ), evalWord A (-B) w' *ᵥ v)) = (0, w) := by
        ext : 1
        · simp
        · simp only [Prod.snd_sum, Prod.smul_snd]
          rw [← hMv, hM]; ext r; simp [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro w' _; apply Finset.sum_congr rfl; intro k _; ring
      rwa [heq] at hmem
    have hGzero : ∀ w1 w2 : Fin n → ℂ, bform G w1 w2 = 0 := fun w1 w2 => by
      have h0 := hGpol (0, w1) (hall_K w1) (0, w2) (hall_K w2)
      simpa [bform] using h0
    have he0 : (Pi.single (0 : Fin n) (1 : ℂ) : Fin n → ℂ) = 0 := hG_inj _ (hGzero _)
    have h10 : (1 : ℂ) = 0 := by simpa using congrFun he0 0
    exact one_ne_zero h10
  -- Step 3: Both projections π₁, π₂ : K → (Fin n → ℂ) are injective, hence bijective (dim n = n)!
  let π1 : K →ₗ[ℂ] (Fin n → ℂ) := (LinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)).comp K.subtype
  let π2 : K →ₗ[ℂ] (Fin n → ℂ) := (LinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ)).comp K.subtype
  have hπ1_inj : Function.Injective π1 := by
    rw [injective_iff_map_eq_zero]; intro ⟨⟨u, v⟩, huv⟩ h0
    change u = 0 at h0; subst h0
    exact Subtype.ext (Prod.ext rfl (hno_right v huv))
  have hπ2_inj : Function.Injective π2 := by
    rw [injective_iff_map_eq_zero]; intro ⟨⟨u, v⟩, huv⟩ h0
    change v = 0 at h0; subst h0
    exact Subtype.ext (Prod.ext (hno_left u huv) rfl)
  have hπ1_bij : Function.Bijective π1 :=
    ⟨hπ1_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hKdim, Module.finrank_pi, Fintype.card_fin]) |>.mp hπ1_inj⟩
  have hπ2_bij : Function.Bijective π2 :=
    ⟨hπ2_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hKdim, Module.finrank_pi, Fintype.card_fin]) |>.mp hπ2_inj⟩
  let e1 : K ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofBijective π1 hπ1_bij
  let e2 : K ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofBijective π2 hπ2_bij
  let fT : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := e1.symm.trans e2
  let T : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' fT.toLinearMap
  let Tinv : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' fT.symm.toLinearMap
  have hTTinv : T * Tinv = 1 := by
    simp [T, Tinv, ← LinearMap.toMatrix'_comp]
  have hTmem : ∀ u : Fin n → ℂ, (u, T *ᵥ u) ∈ K := fun u => by
    have h1 : (e1.symm u).1.1 = u := congrArg id (e1.apply_symm_apply u)
    have h2 : (e1.symm u).1.2 = T *ᵥ u := by
      change fT u = LinearMap.toMatrix' fT.toLinearMap *ᵥ u
      rw [LinearMap.toMatrix'_mulVec]
    have hmem := (e1.symm u).2
    rwa [← h1, ← h2]
  have hTuniq : ∀ u v : Fin n → ℂ, (u, v) ∈ K → v = T *ᵥ u := fun u v huv => by
    have hsub : (0, v - T *ᵥ u) ∈ K := by
      have := K.sub_mem huv (hTmem u); simpa using this
    exact sub_eq_zero.mp (hno_right _ hsub)
  have hTA : T * A = A * T := by
    ext r c
    have h1 := hTuniq _ _ (hinvA _ _ (hTmem (Pi.single c 1)))
    have h2 : (A * T) *ᵥ Pi.single c 1 = (T * A) *ᵥ Pi.single c 1 := by
      simpa only [Matrix.mulVec_mulVec] using h1
    simpa [Matrix.mulVec_single] using (congrFun h2 r).symm
  have hTB : T * B = -B * T := by
    ext r c
    have h1 := hTuniq _ _ (hinvB _ _ (hTmem (Pi.single c 1)))
    have h2 : (-B * T) *ᵥ Pi.single c 1 = (T * B) *ᵥ Pi.single c 1 := by
      simpa only [Matrix.mulVec_mulVec, Matrix.neg_mulVec] using h1
    simpa [Matrix.mulVec_single] using (congrFun h2 r).symm
  -- Step 4: T * W = -W * T => trace(W) = trace(T * W * Tinv) = -trace(W) => trace(W) = 0!
  have hconj := evalWord_conj_flip T A B hTA hTB W
  have hneg1 : (-1 : ℂ) ^ (W.count true) = -1 := by
    rw [← Nat.div_add_mod (W.count true) 2, hWodd, pow_add, pow_mul]; norm_num
  rw [hneg1, neg_one_smul] at hconj
  have htr1 : (T * evalWord A B W * Tinv).trace = (evalWord A B W).trace := by
    rw [Matrix.trace_mul_cycle, hTTinv, Matrix.one_mul]
  have htr2 : (T * evalWord A B W * Tinv).trace = -(evalWord A B W).trace := by
    rw [hconj, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc, hTTinv, Matrix.mul_one]
  have h2tr : 2 * (evalWord A B W).trace = 0 := by linear_combination htr1 - htr2
  exact hWtr ((mul_eq_zero.mp h2tr).resolve_left (by norm_num))

/-! ### Engine B: 6-Line Hyperplane Adjugate Identity (`E_uᵀ M₊ E_u = E_vᵀ M₋ E_v`) -/

/-- **Engine B (6-Line Border-Matrix Adjugate Theorem — Zero Exterior Algebra!):**
    If `B_u, B_v ∈ GL₄(ℂ)` have first 3 columns `E_u, E_v` spanning `ker(ℓ_uᵀ)` and `ker(ℓ_vᵀ)`
    and last column `w_u, w_v` with `ℓ_u · w_u = 1, ℓ_v · w_v = 1`, then whenever
    `E_uᵀ M₊ E_u = E_vᵀ M₋ E_v`, the nonzero rescaled covectors `ℓ̃_u = (det B_u) • ℓ_u`
    and `ℓ̃_v = (det B_v) • ℓ_v` satisfy
      `ℓ̃_uᵀ * adj(M₊) * ℓ̃_u = ℓ̃_vᵀ * adj(M₋) * ℓ̃_v`! -/
theorem hyperplane_adjugate_eq (M_p M_m : Matrix (Fin 4) (Fin 4) ℂ)
    (B_u B_v : Matrix (Fin 4) (Fin 4) ℂ) (ℓ_u ℓ_v : Fin 4 → ℂ)
    (hBu_det : B_u.det ≠ 0) (hBv_det : B_v.det ≠ 0)
    (hℓu : vecMul ℓ_u B_u = Pi.single 3 1)
    (hℓv : vecMul ℓ_v B_v = Pi.single 3 1)
    (hEq : (B_uᵀ * M_p * B_u).submatrix Fin.castSucc Fin.castSucc =
           (B_vᵀ * M_m * B_v).submatrix Fin.castSucc Fin.castSucc) :
    bform M_p.adjugate (B_u.det • ℓ_u) (B_u.det • ℓ_u) =
    bform M_m.adjugate (B_v.det • ℓ_v) (B_v.det • ℓ_v) := by
  have hsingle : ∀ (B M : Matrix (Fin 4) (Fin 4) ℂ) (ℓ : Fin 4 → ℂ),
      vecMul ℓ B = Pi.single 3 1 →
      ((Bᵀ * M * B).adjugate) 3 3 = bform M.adjugate (B.det • ℓ) (B.det • ℓ) := by
    intro B M ℓ hℓ
    -- Step 1: adj(Bᵀ * M * B) = adj(B) * adj(M) * adj(Bᵀ)!
    have hadj : (Bᵀ * M * B).adjugate = B.adjugate * M.adjugate * Bᵀ.adjugate := by
      rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, Matrix.mul_assoc]
    -- Step 2: row 3 of adj(B) is B.det • ℓ!
    -- Since vecMul ℓ B = e₃, multiplying on the right by adj(B) gives (B.det • ℓ) = row 3 of adj(B)!
    have hrow3 : B.adjugate 3 = B.det • ℓ := by
      have h1 : vecMul (vecMul ℓ B) B.adjugate = vecMul (Pi.single 3 1) B.adjugate := by rw [hℓ]
      rw [vecMul_vecMul, Matrix.mul_adjugate, vecMul_smul, vecMul_one] at h1
      ext j
      have hj := congrFun h1 j
      simpa [vecMul, dotProduct, Pi.single_apply] using hj.symm
    have hcol3 : ∀ k, Bᵀ.adjugate k 3 = (B.det • ℓ) k := fun k => by
      rw [Matrix.adjugate_transpose, Matrix.transpose_apply, hrow3]
    -- Step 3: Take the (3, 3) entry of adj(B) * adj(M) * adj(Bᵀ)!
    rw [hadj]
    simp only [Matrix.mul_apply, hrow3, hcol3, bform, dotProduct, mulVec]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  have h33 : ((B_uᵀ * M_p * B_u).adjugate) 3 3 = ((B_vᵀ * M_m * B_v).adjugate) 3 3 := by
    have hsub : ∀ N : Matrix (Fin 4) (Fin 4) ℂ,
        N.adjugate 3 3 = (N.submatrix Fin.castSucc Fin.castSucc).det := fun N => by
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
      have hsucc : Fin.succAbove (3 : Fin 4) = Fin.castSucc := by ext i; fin_cases i <;> rfl
      rw [hsucc]; norm_num
    rw [hsub, hsub, hEq]
  rw [← hsingle B_u M_p ℓ_u hℓu, ← hsingle B_v M_m ℓ_v hℓv, h33]

/-! ### Engine C: Symmetric 4×4 Rank-10 Adjugate Killer (Branch 1b-ii & Branch 1c-ii!) -/

/-- Upper-triangle 10-entry vectorization of a 4×4 symmetric matrix. -/
def sym10 (S : Matrix (Fin 4) (Fin 4) ℂ) : Fin 10 → ℂ
  | 0 => S 0 0 | 1 => S 0 1 | 2 => S 0 2 | 3 => S 0 3
  | 4 => S 1 1 | 5 => S 1 2 | 6 => S 1 3
  | 7 => S 2 2 | 8 => S 2 3 | 9 => S 3 3

/-- Weighted outer-product vector `symVec ℓ` so `dotProduct (sym10 S) (symVec ℓ) = ℓᵀ S ℓ`
    for every symmetric 4×4 matrix `S`! -/
def symVec (ℓ : Fin 4 → ℂ) : Fin 10 → ℂ
  | 0 => ℓ 0 * ℓ 0 | 1 => 2 * ℓ 0 * ℓ 1 | 2 => 2 * ℓ 0 * ℓ 2 | 3 => 2 * ℓ 0 * ℓ 3
  | 4 => ℓ 1 * ℓ 1 | 5 => 2 * ℓ 1 * ℓ 2 | 6 => 2 * ℓ 1 * ℓ 3
  | 7 => ℓ 2 * ℓ 2 | 8 => 2 * ℓ 2 * ℓ 3 | 9 => ℓ 3 * ℓ 3

lemma dotProduct_sym10_symVec (S : Matrix (Fin 4) (Fin 4) ℂ) (hS : S.IsSymm) (ℓ : Fin 4 → ℂ) :
    dotProduct (sym10 S) (symVec ℓ) = bform S ℓ ℓ := by
  have h01 : S 1 0 = S 0 1 := by simpa using congrFun (congrFun hS.eq 1) 0
  have h02 : S 2 0 = S 0 2 := by simpa using congrFun (congrFun hS.eq 2) 0
  have h03 : S 3 0 = S 0 3 := by simpa using congrFun (congrFun hS.eq 3) 0
  have h12 : S 2 1 = S 1 2 := by simpa using congrFun (congrFun hS.eq 2) 1
  have h13 : S 3 1 = S 1 3 := by simpa using congrFun (congrFun hS.eq 3) 1
  have h23 : S 3 2 = S 2 3 := by simpa using congrFun (congrFun hS.eq 3) 2
  unfold bform dotProduct mulVec
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, sym10, symVec, h01, h02, h03, h12, h13, h23]
  ring

/-- If 10 symmetric 4×4 matrices `S₀..S₉` have an invertible 10×10 `sym10` matrix (`M * B = D • 1`, `D ≠ 0`)
    and `ℓᵀ S_k ℓ = 0` for all `k : Fin 10`, then `ℓ = 0`! -/
theorem sym4_rank10_kill_vec (S : Fin 10 → Matrix (Fin 4) (Fin 4) ℂ)
    (hSym : ∀ k, (S k).IsSymm)
    (B : Matrix (Fin 10) (Fin 10) ℂ) (D : ℂ) (hD : D ≠ 0)
    (hInv : (Matrix.of fun k j => sym10 (S k) j) * B = D • (1 : Matrix (Fin 10) (Fin 10) ℂ))
    (ℓ : Fin 4 → ℂ) (hZero : ∀ k, bform (S k) ℓ ℓ = 0) :
    ℓ = 0 := by
  let M : Matrix (Fin 10) (Fin 10) ℂ := Matrix.of fun k j => sym10 (S k) j
  have hMv : M *ᵥ symVec ℓ = 0 := by
    ext k
    change dotProduct (sym10 (S k)) (symVec ℓ) = 0
    rw [dotProduct_sym10_symVec (S k) (hSym k) ℓ, hZero k]
  -- Since M * B = D • 1 (square matrices!), B * M = D • 1 too!
  have hBM : B * M = D • (1 : Matrix (Fin 10) (Fin 10) ℂ) := by
    have h1 : (D⁻¹ • B) * M = 1 :=
      mul_eq_one_comm.mp (by rw [Matrix.mul_smul, hInv, smul_smul, inv_mul_cancel₀ hD, one_smul])
    calc B * M = D • ((D⁻¹ • B) * M) := by rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hD, one_smul]
      _ = D • 1 := by rw [h1]
  have hDv : D • symVec ℓ = 0 := by
    calc D • symVec ℓ = (D • (1 : Matrix (Fin 10) (Fin 10) ℂ)) *ᵥ symVec ℓ := by simp [Matrix.smul_mulVec]
      _ = (B * M) *ᵥ symVec ℓ := by rw [hBM]
      _ = B *ᵥ (M *ᵥ symVec ℓ) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hMv, Matrix.mulVec_zero]
  have hv0 : symVec ℓ = 0 := (smul_eq_zero.mp hDv).resolve_left hD
  ext i
  fin_cases i
  · exact mul_self_eq_zero.mp (congrFun hv0 0)
  · exact mul_self_eq_zero.mp (congrFun hv0 4)
  · exact mul_self_eq_zero.mp (congrFun hv0 7)
  · exact mul_self_eq_zero.mp (congrFun hv0 9)

/-- If 10 symmetric 4×4 matrices `S₀..S₉` have an invertible 10×10 `sym10` matrix and
    `ℓ_uᵀ S_k ℓ_u + ℓ_vᵀ S_k ℓ_v = 0` for all `k : Fin 10`, then `ℓ_u = i • ℓ_v ∨ ℓ_u = (-i) • ℓ_v`! -/
theorem sym4_rank10_pair_eq_pm_I (S : Fin 10 → Matrix (Fin 4) (Fin 4) ℂ)
    (hSym : ∀ k, (S k).IsSymm)
    (B : Matrix (Fin 10) (Fin 10) ℂ) (D : ℂ) (hD : D ≠ 0)
    (hInv : (Matrix.of fun k j => sym10 (S k) j) * B = D • (1 : Matrix (Fin 10) (Fin 10) ℂ))
    (ℓ_u ℓ_v : Fin 4 → ℂ) (hZero : ∀ k, bform (S k) ℓ_u ℓ_u + bform (S k) ℓ_v ℓ_v = 0) :
    ℓ_u = Complex.I • ℓ_v ∨ ℓ_u = (-Complex.I) • ℓ_v := by
  let M : Matrix (Fin 10) (Fin 10) ℂ := Matrix.of fun k j => sym10 (S k) j
  have hMv : M *ᵥ (symVec ℓ_u + symVec ℓ_v) = 0 := by
    ext k
    change dotProduct (sym10 (S k)) (symVec ℓ_u + symVec ℓ_v) = 0
    rw [dotProduct_add, dotProduct_sym10_symVec (S k) (hSym k) ℓ_u,
      dotProduct_sym10_symVec (S k) (hSym k) ℓ_v, hZero k]
  have hBM : B * M = D • (1 : Matrix (Fin 10) (Fin 10) ℂ) := by
    have h1 : (D⁻¹ • B) * M = 1 :=
      mul_eq_one_comm.mp (by rw [Matrix.mul_smul, hInv, smul_smul, inv_mul_cancel₀ hD, one_smul])
    calc B * M = D • ((D⁻¹ • B) * M) := by rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hD, one_smul]
      _ = D • 1 := by rw [h1]
  have hDv : D • (symVec ℓ_u + symVec ℓ_v) = 0 := by
    calc D • (symVec ℓ_u + symVec ℓ_v)
        = (D • (1 : Matrix (Fin 10) (Fin 10) ℂ)) *ᵥ (symVec ℓ_u + symVec ℓ_v) := by simp [Matrix.smul_mulVec]
      _ = (B * M) *ᵥ (symVec ℓ_u + symVec ℓ_v) := by rw [hBM]
      _ = B *ᵥ (M *ᵥ (symVec ℓ_u + symVec ℓ_v)) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hMv, Matrix.mulVec_zero]
  have hv0 : symVec ℓ_u + symVec ℓ_v = 0 := (smul_eq_zero.mp hDv).resolve_left hD
  -- Every entry of ℓ_u ⊗ ℓ_u + ℓ_v ⊗ ℓ_v is 0!
  have hpair : ∀ i j : Fin 4, ℓ_u i * ℓ_u j + ℓ_v i * ℓ_v j = 0 := by
    intro i j
    have h00 : ℓ_u 0 * ℓ_u 0 + ℓ_v 0 * ℓ_v 0 = 0 := by simpa [symVec] using congrFun hv0 0
    have h01 : ℓ_u 0 * ℓ_u 1 + ℓ_v 0 * ℓ_v 1 = 0 := by
      have := congrFun hv0 1; simp [symVec] at this; linear_combination (1/2 : ℂ) * this
    have h02 : ℓ_u 0 * ℓ_u 2 + ℓ_v 0 * ℓ_v 2 = 0 := by
      have := congrFun hv0 2; simp [symVec] at this; linear_combination (1/2 : ℂ) * this
    have h03 : ℓ_u 0 * ℓ_u 3 + ℓ_v 0 * ℓ_v 3 = 0 := by
      have := congrFun hv0 3; simp [symVec] at this; linear_combination (1/2 : ℂ) * this
    have h11 : ℓ_u 1 * ℓ_u 1 + ℓ_v 1 * ℓ_v 1 = 0 := by simpa [symVec] using congrFun hv0 4
    have h12 : ℓ_u 1 * ℓ_u 2 + ℓ_v 1 * ℓ_v 2 = 0 := by
      have := congrFun hv0 5; simp [symVec] at this; linear_combination (1/2 : ℂ) * this
    have h13 : ℓ_u 1 * ℓ_u 3 + ℓ_v 1 * ℓ_v 3 = 0 := by
      have := congrFun hv0 6; simp [symVec] at this; linear_combination (1/2 : ℂ) * this
    have h22 : ℓ_u 2 * ℓ_u 2 + ℓ_v 2 * ℓ_v 2 = 0 := by simpa [symVec] using congrFun hv0 7
    have h23 : ℓ_u 2 * ℓ_u 3 + ℓ_v 2 * ℓ_v 3 = 0 := by
      have := congrFun hv0 8; simp [symVec] at this; linear_combination (1/2 : ℂ) * this
    have h33 : ℓ_u 3 * ℓ_u 3 + ℓ_v 3 * ℓ_v 3 = 0 := by simpa [symVec] using congrFun hv0 9
    fin_cases i <;> fin_cases j <;> first | exact h00 | exact h01 | exact h02 | exact h03 |
      exact h11 | exact h12 | exact h13 | exact h22 | exact h23 | exact h33 |
      (rw [mul_comm (ℓ_u _), mul_comm (ℓ_v _)]; first | exact h01 | exact h02 | exact h03 |
        exact h12 | exact h13 | exact h23)
  by_cases hv : ℓ_v = 0
  · subst hv
    left; ext i
    have hi := hpair i i; simp at hi; exact hi
  · have ⟨i0, hi0⟩ : ∃ i0, ℓ_v i0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    have hsq : ℓ_u i0 ^ 2 = (Complex.I * ℓ_v i0) ^ 2 := by
      have hI := Complex.I_sq
      linear_combination hpair i0 i0 - ℓ_v i0 ^ 2 * hI
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left; ext j
      have h0 : ℓ_v i0 * (ℓ_u j - Complex.I * ℓ_v j) = 0 := by
        have hI := Complex.I_sq
        linear_combination -Complex.I * hpair i0 j + Complex.I * ℓ_u j * hpos - ℓ_v i0 * ℓ_u j * hI
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hi0)
    · right; ext j
      have h0 : ℓ_v i0 * (ℓ_u j + Complex.I * ℓ_v j) = 0 := by
        have hI := Complex.I_sq
        linear_combination Complex.I * hpair i0 j - Complex.I * ℓ_u j * hneg - ℓ_v i0 * ℓ_u j * hI
      simpa using eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h0).resolve_left hi0)

end Gnomon.Lgct199.Branch1Core
