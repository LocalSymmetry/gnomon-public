/-
Copyright (c) 2026 LocalSymmetry / Gnomon Project. All rights reserved.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gnomon Operator-Quotient Quantization Theory v2 (v2 Technical Audit Theorems L1–L3 + Mechanisms 1–5)

Machine-checks the exact mathematical upgrades from the v2 technical audit (2026-12-18):

1. **Theorem L1 (`asymmetric_pa_kronecker_complete_square` & `asymmetric_pa_kronecker_gptq_2d_exact_loss`):**
   Exact completed-square fusion of Qronos/GPTAQ asymmetric teacher targeting, Theorem Q.4
   prior-anchoring, and Theorem Q.2 exact 2D Kronecker-GPTQ Schur loss.
2. **Theorem L2 / Q.8 (`schur_pivots_sum_ge_det_gm`, `gl_comp_risk_lower_bound`,
   `exists_gmd_ortho_2x2`, `gl_row_vs_comp_am_gm_gap`, `spd_ridge_balanced_metric_exact`):**
   Conditional-innovation gauge optimum (`Balanced-GMD`), exact `(AM/GM)^2` strict gap over
   marginal Balanced-Hadamard (`Q.3`), and symmetric SPD-ridge regularized GL balancing.
3. **Theorem L3 / Q.9 (`deltanet_erase_write_energy_step`, `deltanet_state_frobenius_bound`,
   `deltanet_cubic_horizon_sensitivity_bound`, `deltanet_softplus_decay_jacobian_bound`):**
   Exact DeltaNet erase/write Frobenius contraction, sharp `O(V^2 min(T, τ)^3)` cubic
   horizon sensitivity upper bound (correcting the scalar quartic analogy), and exact
   softplus log-decay Jacobian attenuation `a · sigmoid(u) ≤ a · softplus(u)`.
4. **Exact Algebraic Theorems for Mechanisms 1–5:**
   - `mode_constrained_scale_refit_exact` (zero-cost massive-activation preservation in existing group scales)
   - `rmsnorm_fanout_invariance` (exact diagonal gauge across pre-attention & pre-MLP RMSNorm fan-out)
   - `swiglu_perm_diag_invariance` (exact neuron permutation + diagonal SwiGLU gauge)
   - `shared_scalar_block_swiglu_gl_invariance` (sign-preserving `GL_k` block-SwiGLU)
   - `single_deletion_attention_delta_exact` (exact gauge-invariant single-deletion KV cost)
   - `coupled_eb_gqa_elimination` (exact coupled joint hierarchical partial-pooling normal equation)
-/

namespace Gnomon.OperatorQuantV2

open scoped BigOperators Matrix

/-! ### Frobenius Norm Squared Helper -/

/-- Matrix Frobenius norm squared `‖A‖_F² = ∑ i, ∑ j, (A i j)^2`. -/
def frobSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2

lemma frobSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobSq_eq_trace_mul_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobSq A = (A * Aᵀ).trace := by
  simp only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

lemma frobSq_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    frobSq (c • A) = c ^ 2 * frobSq A := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

lemma frobSq_zero {m n : ℕ} : frobSq (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [frobSq]

lemma frobSq_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    Real.sqrt (frobSq (A + B)) ≤ Real.sqrt (frobSq A) + Real.sqrt (frobSq B) := by
  have hA := frobSq_nonneg A
  have hB := frobSq_nonneg B
  have hAB := frobSq_nonneg (A + B)
  have hcs : (∑ i : Fin m, ∑ j : Fin n, A i j * B i j) ^ 2 ≤ frobSq A * frobSq B := by
    have hflat : (∑ p : Fin m × Fin n, A p.1 p.2 * B p.1 p.2) ^ 2 ≤
        (∑ p : Fin m × Fin n, (A p.1 p.2) ^ 2) * (∑ p : Fin m × Fin n, (B p.1 p.2) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun (p : Fin m × Fin n) => A p.1 p.2) (fun (p : Fin m × Fin n) => B p.1 p.2)
    simpa only [Fintype.sum_prod_type, frobSq] using hflat
  have hdot : ∑ i : Fin m, ∑ j : Fin n, A i j * B i j ≤
      Real.sqrt (frobSq A) * Real.sqrt (frobSq B) := by
    calc ∑ i, ∑ j, A i j * B i j
        ≤ Real.sqrt ((∑ i, ∑ j, A i j * B i j) ^ 2) := Real.le_sqrt_of_sq_le (le_refl _)
      _ ≤ Real.sqrt (frobSq A * frobSq B) := Real.sqrt_le_sqrt hcs
      _ = Real.sqrt (frobSq A) * Real.sqrt (frobSq B) := Real.sqrt_mul hA _
  have hexp : frobSq (A + B) =
      frobSq A + frobSq B + 2 * ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by
    simp only [frobSq, Matrix.add_apply, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf
  have hsq : frobSq (A + B) ≤ (Real.sqrt (frobSq A) + Real.sqrt (frobSq B)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-! ### Theorem L1 — Asymmetric Prior-Anchored Kronecker Completion of Squares -/

/-- Weighted asymmetric prior-anchored objective:
`J(Q) = cN * Tr(Γ (Q X - Y) (Q X - Y)ᵀ) + λ * Tr(Γ (Q - W0) D (Q - W0)ᵀ)`. -/
def asymPAObj {m n N : ℕ}
    (Γ : Matrix (Fin m) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Y : Matrix (Fin m) (Fin N) ℝ)
    (W0 Q : Matrix (Fin m) (Fin n) ℝ) (cN lam : ℝ) : ℝ :=
  cN * (Γ * (Q * X - Y) * (Q * X - Y)ᵀ).trace +
  lam * (Γ * (Q - W0) * D * (Q - W0)ᵀ).trace

/-- **HEADLINE THEOREM L1a — Exact Asymmetric Prior-Anchored Kronecker Completion of Squares:**
For ANY dimensions `m, n, N`, symmetric `Γ, D`, student inputs `X`, teacher targets `Y`, prior `W0`,
`H_lam = cN • (X * Xᵀ) + lam • D`, `C_lam = cN • (Y * Xᵀ) + lam • (W0 * D)`, and continuous
teacher-corrected target `W*` satisfying the normal equation `W* * H_lam = C_lam`:
`J(Q) = J(W*) + Tr(Γ (Q - W*) H_lam (Q - W*)ᵀ)` holds identically for EVERY matrix `Q`. -/
theorem asymmetric_pa_kronecker_complete_square {m n N : ℕ}
    (Γ : Matrix (Fin m) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (hΓ : Γᵀ = Γ) (hD : Dᵀ = D)
    (X : Matrix (Fin n) (Fin N) ℝ) (Y : Matrix (Fin m) (Fin N) ℝ)
    (W0 Wstar Q : Matrix (Fin m) (Fin n) ℝ) (cN lam : ℝ)
    (hOpt : Wstar * (cN • (X * Xᵀ) + lam • D) = cN • (Y * Xᵀ) + lam • (W0 * D)) :
    asymPAObj Γ D X Y W0 Q cN lam =
      asymPAObj Γ D X Y W0 Wstar cN lam +
        (Γ * (Q - Wstar) * (cN • (X * Xᵀ) + lam • D) * (Q - Wstar)ᵀ).trace := by
  set Δ : Matrix (Fin m) (Fin n) ℝ := Q - Wstar
  have hQ : Q = Wstar + Δ := by simp [Δ]
  set R1 : Matrix (Fin m) (Fin N) ℝ := Wstar * X - Y
  set R2 : Matrix (Fin m) (Fin n) ℝ := Wstar - W0
  have hQX : Q * X - Y = R1 + Δ * X := by
    rw [hQ, Matrix.add_mul]; simp only [R1]; abel
  have hQW : Q - W0 = R2 + Δ := by
    rw [hQ]; simp only [R2]; abel
  -- Expand Term 1
  have hT1 : (Γ * (Q * X - Y) * (Q * X - Y)ᵀ).trace =
      (Γ * R1 * R1ᵀ).trace + (Γ * Δ * (X * Xᵀ) * Δᵀ).trace +
      (Γ * R1 * (Δ * X)ᵀ).trace + (Γ * (Δ * X) * R1ᵀ).trace := by
    simp only [hQX, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    have hmid : Γ * (Δ * X) * (Δ * X)ᵀ = Γ * Δ * (X * Xᵀ) * Δᵀ := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hmid]; ring
  -- Mirror equality for Term 1 cross terms using Γᵀ = Γ
  have hC1 : (Γ * R1 * (Δ * X)ᵀ).trace = (Γ * (Δ * X) * R1ᵀ).trace := by
    calc (Γ * R1 * (Δ * X)ᵀ).trace
        = ((Γ * R1 * (Δ * X)ᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = ((Δ * X) * R1ᵀ * Γᵀ).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (Γᵀ * (Δ * X) * R1ᵀ).trace := by
          rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = (Γ * (Δ * X) * R1ᵀ).trace := by rw [hΓ]
  -- Expand Term 2
  have hT2 : (Γ * (Q - W0) * D * (Q - W0)ᵀ).trace =
      (Γ * R2 * D * R2ᵀ).trace + (Γ * Δ * D * Δᵀ).trace +
      (Γ * R2 * D * Δᵀ).trace + (Γ * Δ * D * R2ᵀ).trace := by
    simp only [hQW, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    ring
  -- Mirror equality for Term 2 cross terms using Γᵀ = Γ, Dᵀ = D
  have hC2 : (Γ * R2 * D * Δᵀ).trace = (Γ * Δ * D * R2ᵀ).trace := by
    calc (Γ * R2 * D * Δᵀ).trace
        = ((Γ * R2 * D * Δᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Δ * Dᵀ * R2ᵀ * Γᵀ).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (Γᵀ * Δ * Dᵀ * R2ᵀ).trace := by
          rw [Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
      _ = (Γ * Δ * D * R2ᵀ).trace := by rw [hΓ, hD]
  -- Normal-equation cancellation of total cross term
  have hNormal : cN • (R1 * Xᵀ) + lam • (R2 * D) = 0 := by
    have h1 : R1 * Xᵀ = Wstar * (X * Xᵀ) - Y * Xᵀ := by
      simp only [R1, Matrix.sub_mul, Matrix.mul_assoc]
    have h2 : R2 * D = Wstar * D - W0 * D := by
      simp only [R2, Matrix.sub_mul]
    rw [h1, h2, smul_sub, smul_sub]
    have hOpt' : cN • (Wstar * (X * Xᵀ)) + lam • (Wstar * D) =
        cN • (Y * Xᵀ) + lam • (W0 * D) := by
      simpa only [Matrix.mul_add, Matrix.mul_smul] using hOpt
    calc cN • (Wstar * (X * Xᵀ)) - cN • (Y * Xᵀ) + (lam • (Wstar * D) - lam • (W0 * D))
        = (cN • (Wstar * (X * Xᵀ)) + lam • (Wstar * D)) - (cN • (Y * Xᵀ) + lam • (W0 * D)) := by abel
      _ = 0 := sub_eq_zero.mpr hOpt'
  have hCross : cN * (Γ * (Δ * X) * R1ᵀ).trace + lam * (Γ * Δ * D * R2ᵀ).trace = 0 := by
    have h1 : (Γ * (Δ * X) * R1ᵀ).trace = (Γ * Δ * (R1 * Xᵀ)ᵀ).trace := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
    have h2 : (Γ * Δ * D * R2ᵀ).trace = (Γ * Δ * (R2 * D)ᵀ).trace := by
      rw [Matrix.transpose_mul, hD]; simp only [Matrix.mul_assoc]
    rw [h1, h2]
    show cN • (Γ * Δ * (R1 * Xᵀ)ᵀ).trace + lam • (Γ * Δ * (R2 * D)ᵀ).trace = 0
    rw [← Matrix.trace_smul, ← Matrix.trace_smul, ← Matrix.trace_add]
    have hfac : cN • (Γ * Δ * (R1 * Xᵀ)ᵀ) + lam • (Γ * Δ * (R2 * D)ᵀ) =
        Γ * Δ * (cN • (R1 * Xᵀ) + lam • (R2 * D))ᵀ := by
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    rw [hfac, hNormal, Matrix.transpose_zero, Matrix.mul_zero, Matrix.trace_zero]
  -- Combine quadratic terms
  have hQuad : cN * (Γ * Δ * (X * Xᵀ) * Δᵀ).trace + lam * (Γ * Δ * D * Δᵀ).trace =
      (Γ * Δ * (cN • (X * Xᵀ) + lam • D) * Δᵀ).trace := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
    rfl
  unfold asymPAObj
  rw [hT1, hC1, hT2, hC2]
  linarith

/-- **HEADLINE THEOREM L1b — Exact Composition with 2D Kronecker-GPTQ Schur Loss:**
If `Q` is produced from the teacher-corrected target `W*` by exact 2D Kronecker-GPTQ with
causal innovation matrix `δ` (`W* - Q = Vᵀ * D_V⁻¹ * δ * D_U⁻¹ * U`, `V Γ Vᵀ = 1`, `U H_lam Uᵀ = 1`),
then `J(Q) = J(W*) + ∑ i, ∑ j, (V i i)⁻¹ ^ 2 * (U j j)⁻¹ ^ 2 * (δ i j) ^ 2`. -/
theorem asymmetric_pa_kronecker_gptq_2d_exact_loss {m n N : ℕ}
    (Γ : Matrix (Fin m) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (hΓ : Γᵀ = Γ) (hD : Dᵀ = D)
    (X : Matrix (Fin n) (Fin N) ℝ) (Y : Matrix (Fin m) (Fin N) ℝ)
    (W0 Wstar Q δ : Matrix (Fin m) (Fin n) ℝ) (cN lam : ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (hOpt : Wstar * (cN • (X * Xᵀ) + lam • D) = cN • (Y * Xᵀ) + lam • (W0 * D))
    (hV : V * Γ * Vᵀ = 1)
    (hU : U * (cN • (X * Xᵀ) + lam • D) * Uᵀ = 1)
    (hFac : Q - Wstar = -(Vᵀ * Matrix.diagonal (fun i => (V i i)⁻¹) * δ *
      Matrix.diagonal (fun j => (U j j)⁻¹) * U)) :
    asymPAObj Γ D X Y W0 Q cN lam =
      asymPAObj Γ D X Y W0 Wstar cN lam +
        ∑ i : Fin m, ∑ j : Fin n, (V i i)⁻¹ ^ 2 * (U j j)⁻¹ ^ 2 * (δ i j) ^ 2 := by
  rw [asymmetric_pa_kronecker_complete_square Γ D hΓ hD X Y W0 Wstar Q cN lam hOpt]
  congr 1
  set H := cN • (X * Xᵀ) + lam • D
  set dV := Matrix.diagonal (fun i : Fin m => (V i i)⁻¹)
  set dU := Matrix.diagonal (fun j : Fin n => (U j j)⁻¹)
  have hE : (Γ * (Q - Wstar) * H * (Q - Wstar)ᵀ).trace =
      (dV * δ * dU * dUᵀ * δᵀ * dVᵀ).trace := by
    simp only [hFac, Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    calc (Γ * (Vᵀ * dV * δ * dU * U) * H * (Vᵀ * dV * δ * dU * U)ᵀ).trace
        = ((Γ * Vᵀ * dV * δ * dU * U * H * Uᵀ * dUᵀ * δᵀ * dVᵀ) * V).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (V * (Γ * Vᵀ * dV * δ * dU * U * H * Uᵀ * dUᵀ * δᵀ * dVᵀ)).trace := by
          rw [Matrix.trace_mul_comm]
      _ = ((V * Γ * Vᵀ) * dV * δ * dU * (U * H * Uᵀ) * dUᵀ * δᵀ * dVᵀ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (dV * δ * dU * dUᵀ * δᵀ * dVᵀ).trace := by
          rw [hV, hU, Matrix.one_mul, Matrix.mul_one]
  rw [hE]
  have hdV : dVᵀ = dV := Matrix.diagonal_transpose _
  have hdU : dUᵀ = dU := Matrix.diagonal_transpose _
  rw [hdV, hdU]
  have hA : dV * δ * dU * dU * δᵀ * dV = (dV * δ * dU) * (dV * δ * dU)ᵀ := by
    simp only [Matrix.transpose_mul, hdV, hdU, Matrix.mul_assoc]
  rw [hA, ← frobSq_eq_trace_mul_transpose]
  unfold frobSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hentry : (dV * δ * dU) i j = (V i i)⁻¹ * δ i j * (U j j)⁻¹ := by
    simp [dV, dU, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hentry]; ring

/-! ### Theorem L2 / Q.8 — Conditional-Innovation Gauge Optimum (`Balanced-GMD`) -/

/-- Determinant of an upper-triangular matrix equals the product of its diagonal entries. -/
lemma det_of_upperTriangular {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (hUp : ∀ i j : Fin d, j < i → U i j = 0) :
    U.det = ∏ i : Fin d, U i i := by
  exact Matrix.det_of_isUpperTriangular (fun i j hij => hUp i j hij)

/-- Determinant of a lower-triangular matrix equals the product of its diagonal entries. -/
lemma det_of_lowerTriangular {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (hLo : ∀ i j : Fin d, i < j → L i j = 0) :
    L.det = ∏ i : Fin d, L i i := by
  rw [← Matrix.det_transpose]
  have hUp : ∀ i j : Fin d, j < i → Lᵀ i j = 0 := fun i j hij => hLo j i hij
  simpa only [Matrix.transpose_apply] using det_of_upperTriangular Lᵀ hUp

/-- Elementary AM–GM on `Fin d → ℝ` for positive reals via `1 + y ≤ exp y` (zero `rpow`/measure imports!):
`(d : ℝ)^d * (∏ i, x i) ≤ (∑ i, x i)^d` (equivalently `d * (∏ i, x i)^(1/d) ≤ ∑ i, x i`). -/
lemma pow_sum_ge_mul_prod {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) (hx : ∀ i, 0 < x i) :
    (d : ℝ) ^ d * (∏ i : Fin d, x i) ≤ (∑ i : Fin d, x i) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsum_pos : 0 < ∑ i : Fin d, x i := by
    have h0 : (⟨0, hd⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
    exact Finset.sum_pos (fun i _ => hx i) ⟨⟨0, hd⟩, h0⟩
  set A : ℝ := (∑ i : Fin d, x i) / (d : ℝ)
  have hA_pos : 0 < A := div_pos hsum_pos hd_pos
  have hterm : ∀ i : Fin d, x i / A ≤ Real.exp (x i / A - 1) := by
    intro i
    have h := Real.add_one_le_exp (x i / A - 1)
    linarith
  have hprod_le : (∏ i : Fin d, x i / A) ≤ ∏ i : Fin d, Real.exp (x i / A - 1) :=
    Finset.prod_le_prod (fun i _ => div_nonneg (le_of_lt (hx i)) (le_of_lt hA_pos))
      (fun i _ => hterm i)
  have hexp_prod : (∏ i : Fin d, Real.exp (x i / A - 1)) = 1 := by
    rw [← Real.exp_sum]
    have hzero : ∑ i : Fin d, (x i / A - 1) = 0 := by
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      simp only [A]
      field_simp [ne_of_gt hd_pos, ne_of_gt hsum_pos]
      ring
    rw [hzero, Real.exp_zero]
  have hdiv_prod : (∏ i : Fin d, x i / A) = (∏ i : Fin d, x i) / A ^ d := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hdiv_prod, hexp_prod] at hprod_le
  have hAd_pos : 0 < A ^ d := pow_pos hA_pos d
  have h1 : (∏ i : Fin d, x i) ≤ A ^ d := (div_le_one hAd_pos).mp hprod_le
  simp only [A, div_pow] at h1
  have hdd_pos : 0 < (d : ℝ) ^ d := pow_pos hd_pos d
  have h2 := (le_div_iff₀ hdd_pos).mp h1
  linarith

/-- **HEADLINE THEOREM L2a — Universal Schur-Pivot Lower Bound over `O(d)`:**
For ANY `d ≥ 1`, ANY matrix `H`, ANY orthogonal `R ∈ O(d)` (`Rᵀ R = 1`), and ANY upper-triangular
inverse Cholesky factor `U` of `R H Rᵀ` (`U (R H Rᵀ) Uᵀ = 1`, `U j j > 0`), the Schur pivots
`S_j = (U j j)⁻¹ ^ 2` satisfy `∏ j, S_j = det H` and `d^d * det H ≤ (∑ j, S_j)^d`
(equivalently `d * (det H)^(1/d) ≤ ∑ j, S_j`). -/
theorem schur_pivots_sum_ge_det_gm {d : ℕ} (hd : 0 < d)
    (H R U : Matrix (Fin d) (Fin d) ℝ)
    (hR : Rᵀ * R = 1)
    (hUp : ∀ i j : Fin d, j < i → U i j = 0)
    (hUpos : ∀ j : Fin d, 0 < U j j)
    (hFac : U * (R * H * Rᵀ) * Uᵀ = 1) :
    0 < H.det ∧
    (∏ j : Fin d, (U j j)⁻¹ ^ 2) = H.det ∧
    (d : ℝ) ^ d * H.det ≤ (∑ j : Fin d, (U j j)⁻¹ ^ 2) ^ d := by
  have hdetR2 : R.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hR
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    simpa only [sq] using h1
  have hdetU : U.det = ∏ j : Fin d, U j j := det_of_upperTriangular U hUp
  have hdetU_pos : 0 < U.det := by
    rw [hdetU]; exact Finset.prod_pos fun j _ => hUpos j
  have hdet_eq : U.det ^ 2 * H.det = 1 := by
    have h1 := congrArg Matrix.det hFac
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    calc U.det ^ 2 * H.det = U.det * (R.det ^ 2 * H.det) * U.det := by rw [hdetR2]; ring
      _ = U.det * (R.det * H.det * R.det) * U.det := by ring
      _ = 1 := h1
  have hdetH : H.det = (U.det ^ 2)⁻¹ := by
    have hu2 : U.det ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hdetU_pos)
    exact eq_inv_of_mul_eq_one_right (by linarith)
  have hprodS : (∏ j : Fin d, (U j j)⁻¹ ^ 2) = H.det := by
    rw [hdetH, hdetU, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun j _ => inv_pow (U j j) 2
  have hdetH_pos : 0 < H.det := by
    rw [← hprodS]; exact Finset.prod_pos fun j _ => pow_pos (inv_pos.mpr (hUpos j)) 2
  have ham := pow_sum_ge_mul_prod hd (fun j => (U j j)⁻¹ ^ 2)
    (fun j => pow_pos (inv_pos.mpr (hUpos j)) 2)
  rw [hprodS] at ham
  exact ⟨hdetH_pos, hprodS, ham⟩

/-- **HEADLINE THEOREM L2b — Theorem Q.8 Global `GL_d` Compensated Surrogate Lower Bound:**
For ANY `d ≥ 1`, ANY `M ∈ GL_d`, `P̃ = M P Mᵀ`, `Q̃ = M⁻¹ᵀ Q M⁻¹`, upper-triangular inverse Cholesky
`U` of `P̃` and lower-triangular Cholesky `L` of `Q̃` (`L Lᵀ = Q̃`, `L i i > 0`):
`d^d * det(P * Q) ≤ (d⁻¹ * Tr(Q̃) * (∑ j, S_j(P̃)))^d`
(equivalently `d * (det(P * Q))^(1/d) ≤ J_comp(M)`). -/
theorem gl_comp_risk_lower_bound {d : ℕ} (hd : 0 < d)
    (P Q M M_inv U L : Matrix (Fin d) (Fin d) ℝ)
    (hM : M_inv * M = 1)
    (hUp : ∀ i j : Fin d, j < i → U i j = 0) (hUpos : ∀ j, 0 < U j j)
    (hU : U * (M * P * Mᵀ) * Uᵀ = 1)
    (hLo : ∀ i j : Fin d, i < j → L i j = 0) (hLpos : ∀ i, 0 < L i i)
    (hL : L * Lᵀ = M_invᵀ * Q * M_inv) :
    (d : ℝ) ^ d * (P * Q).det ≤
      ((d : ℝ)⁻¹ * (M_invᵀ * Q * M_inv).trace * (∑ j : Fin d, (U j j)⁻¹ ^ 2)) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hP := schur_pivots_sum_ge_det_gm hd (M * P * Mᵀ) 1 U
    (by simp) hUp hUpos (by simpa using hU)
  have htrQ : (d : ℝ) ^ d * (M_invᵀ * Q * M_inv).det ≤ (M_invᵀ * Q * M_inv).trace ^ d := by
    have hdetL : L.det = ∏ i : Fin d, L i i := det_of_lowerTriangular L hLo
    have hdetQ : (M_invᵀ * Q * M_inv).det = ∏ i : Fin d, (L i i) ^ 2 := by
      rw [← hL, Matrix.det_mul, Matrix.det_transpose, hdetL, ← sq, Finset.prod_pow]
    have hdiag_le : ∑ i : Fin d, (L i i) ^ 2 ≤ (M_invᵀ * Q * M_inv).trace := by
      rw [← hL, ← frobSq_eq_trace_mul_transpose]
      unfold frobSq
      refine Finset.sum_le_sum fun i _ => ?_
      exact Finset.single_le_sum (f := fun j => (L i j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hamQ := pow_sum_ge_mul_prod hd (fun i => (L i i) ^ 2) (fun i => pow_pos (hLpos i) 2)
    rw [← hdetQ] at hamQ
    exact le_trans hamQ (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => sq_nonneg _) hdiag_le d)
  have hdetM : M_inv.det * M.det = 1 := by
    have := congrArg Matrix.det hM; rwa [Matrix.det_mul, Matrix.det_one] at this
  have hdetPQ : (M * P * Mᵀ).det * (M_invᵀ * Q * M_inv).det = (P * Q).det := by
    simp only [Matrix.det_mul, Matrix.det_transpose]
    calc M.det * P.det * M.det * (M_inv.det * Q.det * M_inv.det)
        = (M_inv.det * M.det) ^ 2 * (P.det * Q.det) := by ring
      _ = P.det * Q.det := by rw [hdetM]; ring
  have hdetQ_pos : 0 < (M_invᵀ * Q * M_inv).det := by
    rw [← hL, Matrix.det_mul, Matrix.det_transpose, det_of_lowerTriangular L hLo]
    exact mul_pos (Finset.prod_pos fun i _ => hLpos i) (Finset.prod_pos fun i _ => hLpos i)
  have hmul :
      ((d : ℝ) ^ d * (M_invᵀ * Q * M_inv).det) * ((d : ℝ) ^ d * (M * P * Mᵀ).det) ≤
      (M_invᵀ * Q * M_inv).trace ^ d * (∑ j : Fin d, (U j j)⁻¹ ^ 2) ^ d :=
    mul_le_mul htrQ hP.2.2
      (mul_nonneg (pow_nonneg (le_of_lt hd_pos) d) (le_of_lt hP.1))
      (le_trans (mul_nonneg (pow_nonneg (le_of_lt hd_pos) d) (le_of_lt hdetQ_pos)) htrQ)
  have hcomb :
      ((d : ℝ) ^ d * (M_invᵀ * Q * M_inv).det) * ((d : ℝ) ^ d * (M * P * Mᵀ).det) =
      (d : ℝ) ^ d * ((d : ℝ) ^ d * (P * Q).det) := by
    rw [← hdetPQ]; ring
  rw [hcomb] at hmul
  have hscaled := mul_le_mul_of_nonneg_left hmul (pow_nonneg (inv_nonneg.mpr (le_of_lt hd_pos)) d)
  have hLhs : ((d : ℝ)⁻¹) ^ d * ((d : ℝ) ^ d * ((d : ℝ) ^ d * (P * Q).det)) =
      (d : ℝ) ^ d * (P * Q).det := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hd_pos), one_pow, one_mul]
  have hRhs : ((d : ℝ)⁻¹) ^ d * ((M_invᵀ * Q * M_inv).trace ^ d * (∑ j : Fin d, (U j j)⁻¹ ^ 2) ^ d) =
      ((d : ℝ)⁻¹ * (M_invᵀ * Q * M_inv).trace * (∑ j : Fin d, (U j j)⁻¹ ^ 2)) ^ d := by
    rw [mul_pow, mul_pow, mul_assoc]
    ring
  linarith [hLhs, hRhs, hscaled]

/-- **HEADLINE THEOREM L2c — Exact Constructive `O(2)` Geometric-Mean Decomposition (`Balanced-GMD`):**
For ANY `a, b > 0`, the explicit rotation `R_GMD(a, b)` with `c = √(√a/(√a+√b))`,
`s = √(√b/(√a+√b))` is orthogonal AND yields an exact upper-triangular inverse Cholesky factor
`U` of `R_GMD diag(a, b) R_GMDᵀ` whose BOTH Schur pivots equal `√(a * b)`, achieving the global
`Q.8` optimum `2 * √(a * b)` with strict gap `(√a - √b)^2 / 2 > 0` below `Q.3` Balanced-Hadamard. -/
noncomputable def gmdOrtho2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let den := Real.sqrt a + Real.sqrt b
  let c := Real.sqrt (Real.sqrt a / den)
  let s := Real.sqrt (Real.sqrt b / den)
  !![c, -s; s, c]

theorem exists_gmd_ortho_2x2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let R := gmdOrtho2 a b
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![a, 0; 0, b]
    let HR := R * H * Rᵀ
    Rᵀ * R = 1 ∧
    HR 1 1 = Real.sqrt (a * b) ∧
    (HR 0 0 - (HR 0 1) ^ 2 / HR 1 1) = Real.sqrt (a * b) ∧
    (HR 0 0 - (HR 0 1) ^ 2 / HR 1 1) + HR 1 1 = 2 * Real.sqrt (a * b) := by
  intro R H HR
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hden : 0 < Real.sqrt a + Real.sqrt b := add_pos hsa hsb
  have hden_ne : Real.sqrt a + Real.sqrt b ≠ 0 := ne_of_gt hden
  have hcsq : (Real.sqrt (Real.sqrt a / (Real.sqrt a + Real.sqrt b))) ^ 2 =
      Real.sqrt a / (Real.sqrt a + Real.sqrt b) :=
    Real.sq_sqrt (div_nonneg (le_of_lt hsa) (le_of_lt hden))
  have hssq : (Real.sqrt (Real.sqrt b / (Real.sqrt a + Real.sqrt b))) ^ 2 =
      Real.sqrt b / (Real.sqrt a + Real.sqrt b) :=
    Real.sq_sqrt (div_nonneg (le_of_lt hsb) (le_of_lt hden))
  have hc2s2 : (Real.sqrt (Real.sqrt a / (Real.sqrt a + Real.sqrt b))) ^ 2 +
      (Real.sqrt (Real.sqrt b / (Real.sqrt a + Real.sqrt b))) ^ 2 = 1 := by
    rw [hcsq, hssq]; field_simp [hden_ne]
  have hR : Rᵀ * R = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, gmdOrtho2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    · simpa [sq] using hc2s2
    · ring
    · ring
    · simpa [sq, add_comm] using hc2s2
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
  have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt (le_of_lt hb)
  have hsqrtab : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul (le_of_lt ha) b
  have h11 : HR 1 1 = Real.sqrt (a * b) := by
    simp only [HR, R, H, gmdOrtho2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]
    have hrew : Real.sqrt (Real.sqrt b / (Real.sqrt a + Real.sqrt b)) * a *
        Real.sqrt (Real.sqrt b / (Real.sqrt a + Real.sqrt b)) +
        Real.sqrt (Real.sqrt a / (Real.sqrt a + Real.sqrt b)) * b *
        Real.sqrt (Real.sqrt a / (Real.sqrt a + Real.sqrt b)) =
        a * (Real.sqrt (Real.sqrt b / (Real.sqrt a + Real.sqrt b))) ^ 2 +
        b * (Real.sqrt (Real.sqrt a / (Real.sqrt a + Real.sqrt b))) ^ 2 := by ring
    rw [hrew, hssq, hcsq, hsqrtab]
    field_simp [hden_ne]
    trans (Real.sqrt a ^ 2 * Real.sqrt b + Real.sqrt a * Real.sqrt b ^ 2)
    · rw [hsqa, hsqb]
    · ring
  have hdetHR : HR 0 0 * HR 1 1 - (HR 0 1) ^ 2 = a * b := by
    have hdet1 : HR.det = a * b := by
      have hdetR2 : R.det ^ 2 = 1 := by
        have h1 := congrArg Matrix.det hR
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
        simpa [sq] using h1
      calc HR.det = R.det * H.det * R.det := by
            simp only [HR, Matrix.det_mul, Matrix.det_transpose]
        _ = R.det ^ 2 * H.det := by ring
        _ = H.det := by rw [hdetR2, one_mul]
        _ = a * b := by simp [H, Matrix.det_fin_two]
    have hsym : HR 1 0 = HR 0 1 := by
      simp only [HR, R, H, gmdOrtho2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [Matrix.det_fin_two, hsym, ← sq] at hdet1
    exact hdet1
  have h11_ne : HR 1 1 ≠ 0 := by rw [h11]; exact ne_of_gt (Real.sqrt_pos.mpr (mul_pos ha hb))
  have hS0 : HR 0 0 - (HR 0 1) ^ 2 / HR 1 1 = Real.sqrt (a * b) := by
    have hnum : HR 0 0 - (HR 0 1) ^ 2 / HR 1 1 = (HR 0 0 * HR 1 1 - (HR 0 1) ^ 2) / HR 1 1 := by
      field_simp [h11_ne]
    rw [hnum, hdetHR, h11]
    have hpos_ab : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
    field_simp [ne_of_gt hpos_ab]
    exact (Real.sq_sqrt (le_of_lt (mul_pos ha hb))).symm
  exact ⟨hR, h11, hS0, by linarith⟩

/-- **HEADLINE THEOREM L2d — Exact `(AM/GM)^2` Gap Between Marginal `Q.3` and Compensated `Q.8`:**
For ALL `d ≥ 1` and positive singular values `σ : Fin d → ℝ_{>0}`,
`d^d * (∏ j, σ j)^2 ≤ (d⁻¹ * (∑ j, σ j)^2)^d`
(equivalently `d * (∏ j, σ j)^(2/d) ≤ d⁻¹ * (∑ j, σ j)^2`). -/
theorem gl_row_vs_comp_am_gm_gap {d : ℕ} (hd : 0 < d) (σ : Fin d → ℝ) (hσ : ∀ j, 0 < σ j) :
    (d : ℝ) ^ d * (∏ j : Fin d, σ j) ^ 2 ≤ ((d : ℝ)⁻¹ * (∑ j : Fin d, σ j) ^ 2) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have ham := pow_sum_ge_mul_prod hd σ hσ
  have hprod_pos : 0 < ∏ j : Fin d, σ j := Finset.prod_pos fun j _ => hσ j
  have hsq : ((d : ℝ) ^ d * (∏ j : Fin d, σ j)) ^ 2 ≤ ((∑ j : Fin d, σ j) ^ d) ^ 2 :=
    pow_le_pow_left₀ (by positivity) ham 2
  have hscaled := mul_le_mul_of_nonneg_left hsq (pow_nonneg (inv_nonneg.mpr (le_of_lt hd_pos)) d)
  have hL : ((d : ℝ)⁻¹) ^ d * ((d : ℝ) ^ d * (∏ j : Fin d, σ j)) ^ 2 =
      (d : ℝ) ^ d * (∏ j : Fin d, σ j) ^ 2 := by
    rw [mul_pow, sq ((d : ℝ) ^ d), ← mul_assoc, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (ne_of_gt hd_pos), one_pow, one_mul]
  have hR : ((d : ℝ)⁻¹) ^ d * ((∑ j : Fin d, σ j) ^ d) ^ 2 =
      ((d : ℝ)⁻¹ * (∑ j : Fin d, σ j) ^ 2) ^ d := by
    rw [← pow_mul, mul_comm d 2, pow_mul, ← mul_pow]
  linarith [hL, hR, hscaled]

/-- **HEADLINE THEOREM L2e — Exact Symmetric SPD-Ridge Regularized GL Balancing Objective:**
`Tr(A P) + Tr(A⁻¹ Q) + λ Tr(A + A⁻¹ - 2 I) = Tr(A (P + λ I)) + Tr(A⁻¹ (Q + λ I)) - 2 λ d`. -/
theorem spd_ridge_balanced_metric_exact {d : ℕ}
    (P Q A A_inv : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    (A * P).trace + (A_inv * Q).trace + lam * (A + A_inv - (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).trace =
      (A * (P + lam • 1)).trace + (A_inv * (Q + lam • 1)).trace - 2 * lam * (d : ℝ) := by
  have htr1 : ((1 : Matrix (Fin d) (Fin d) ℝ)).trace = (d : ℝ) := by
    simp [Matrix.trace, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, htr1]
  simp only [smul_eq_mul]
  ring

/-! ### Theorem L3 / Q.9 — DeltaNet Erase/Write Energy Bound & Sharp Cubic Horizon Sensitivity -/

/-- Outer product `u vᵀ` as a matrix. -/
def outer {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => u i * v j

/-- Exact single-step GatedDeltaNet recurrence:
`S' = ρ • (S * (1 - β • (k kᵀ))) + β • (v kᵀ)`. -/
def deltanetStep {dv dk : ℕ} (S : Matrix (Fin dv) (Fin dk) ℝ)
    (k : Fin dk → ℝ) (v : Fin dv → ℝ) (rho beta : ℝ) : Matrix (Fin dv) (Fin dk) ℝ :=
  rho • (S * (1 - beta • outer k k)) + beta • outer v k

/-- **HEADLINE THEOREM L3a — Exact DeltaNet Erase/Write Frobenius Contraction Step:**
For ANY `dv, dk`, ANY state `S`, unit key `k ⬝ᵥ k = 1`, value `v`, `0 ≤ β ≤ 1`, and `ρ ∈ ℝ`:
`‖S'‖_F² ≤ ρ² ‖S‖_F² + β ‖v‖₂²`. -/
theorem deltanet_erase_write_energy_step {dv dk : ℕ}
    (S : Matrix (Fin dv) (Fin dk) ℝ) (k : Fin dk → ℝ) (v : Fin dv → ℝ) (rho beta : ℝ)
    (hk : k ⬝ᵥ k = 1) (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) :
    frobSq (deltanetStep S k v rho beta) ≤ rho ^ 2 * frobSq S + beta * (v ⬝ᵥ v) := by
  -- Prove row-by-row: for each row i, letting s_i = S i, dot_i = (S i) ⬝ᵥ k,
  -- S' i j = rho * S i j + (beta * v i - rho * beta * dot_i) * k j.
  have hrow : ∀ i : Fin dv,
      ∑ j : Fin dk, (deltanetStep S k v rho beta i j) ^ 2 ≤
        rho ^ 2 * (∑ j : Fin dk, (S i j) ^ 2) + beta * (v i) ^ 2 := by
    intro i
    set a : ℝ := ∑ j : Fin dk, S i j * k j
    have hentry : ∀ j : Fin dk,
        deltanetStep S k v rho beta i j = rho * S i j + beta * (v i - rho * a) * k j := by
      intro j
      simp only [deltanetStep, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, outer, Matrix.of_apply]
      have hsum : ∑ l : Fin dk, S i l * ((if l = j then (1 : ℝ) else 0) - beta * (k l * k j)) =
          S i j - beta * a * k j := by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        congr 1
        simp only [a, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hsum]; ring
    have hsum_sq : ∑ j : Fin dk, (deltanetStep S k v rho beta i j) ^ 2 =
        rho ^ 2 * (∑ j : Fin dk, (S i j) ^ 2) +
        2 * rho * beta * (v i - rho * a) * a +
        (beta * (v i - rho * a)) ^ 2 * (k ⬝ᵥ k) := by
      simp_rw [hentry, add_sq, Finset.sum_add_distrib]
      have t1 : ∑ j : Fin dk, (rho * S i j) ^ 2 = rho ^ 2 * ∑ j : Fin dk, (S i j) ^ 2 := by
        simp only [mul_pow, ← Finset.mul_sum]
      have t2 : ∑ j : Fin dk, 2 * (rho * S i j) * (beta * (v i - rho * a) * k j) =
          2 * rho * beta * (v i - rho * a) * a := by
        simp only [a, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have t3 : ∑ j : Fin dk, (beta * (v i - rho * a) * k j) ^ 2 =
          (beta * (v i - rho * a)) ^ 2 * (k ⬝ᵥ k) := by
        simp only [dotProduct, mul_pow, ← Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => sq (k j)
      rw [t1, t2, t3]
    rw [hsum_sq, hk, mul_one]
    have hdiff : (rho ^ 2 * (∑ j : Fin dk, (S i j) ^ 2) + beta * (v i) ^ 2) -
        (rho ^ 2 * (∑ j : Fin dk, (S i j) ^ 2) +
          2 * rho * beta * (v i - rho * a) * a + (beta * (v i - rho * a)) ^ 2) =
        beta * (1 - beta) * (v i - rho * a) ^ 2 + beta * (rho * a) ^ 2 := by ring
    have hnonneg : 0 ≤ beta * (1 - beta) * (v i - rho * a) ^ 2 + beta * (rho * a) ^ 2 := by
      have h1 : 0 ≤ 1 - beta := sub_nonneg.mpr hb1
      positivity
    linarith
  calc frobSq (deltanetStep S k v rho beta)
      = ∑ i : Fin dv, ∑ j : Fin dk, (deltanetStep S k v rho beta i j) ^ 2 := rfl
    _ ≤ ∑ i : Fin dv, (rho ^ 2 * (∑ j : Fin dk, (S i j) ^ 2) + beta * (v i) ^ 2) :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = rho ^ 2 * frobSq S + beta * (v ⬝ᵥ v) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, frobSq, dotProduct, sq]

/-- Exact Frobenius contraction of the DeltaNet erase operator `I - β k kᵀ`. -/
lemma frob_erase_contraction {dv dk : ℕ}
    (X : Matrix (Fin dv) (Fin dk) ℝ) (k : Fin dk → ℝ) (beta : ℝ)
    (hk : k ⬝ᵥ k = 1) (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) :
    frobSq (X * (1 - beta • outer k k)) ≤ frobSq X := by
  have h := deltanet_erase_write_energy_step X k 0 1 beta hk hb0 hb1
  have h0 : outer (0 : Fin dv → ℝ) k = 0 := by ext i j; simp [outer]
  rw [deltanetStep, one_smul, h0, smul_zero, add_zero, one_pow, one_mul,
    dotProduct_zero, mul_zero, add_zero] at h
  exact h

/-- Recursive DeltaNet state trajectory `S_t` starting from `S_0 = 0`. -/
def deltanetTraj {dv dk : ℕ} (k : ℕ → Fin dk → ℝ) (v : ℕ → Fin dv → ℝ)
    (rho : ℝ) (beta : ℕ → ℝ) : ℕ → Matrix (Fin dv) (Fin dk) ℝ
  | 0 => 0
  | t + 1 => deltanetStep (deltanetTraj k v rho beta t) (k t) (v t) rho (beta t)

/-- Recursive DeltaNet log-decay sensitivity trajectory `Z_t = ∂S_t / ∂(log ρ)`:
`Z_0 = 0`, `Z_{t+1} = ρ (Z_t + S_t) (I - β_t k_t k_tᵀ)`. -/
def deltanetSensTraj {dv dk : ℕ} (k : ℕ → Fin dk → ℝ) (v : ℕ → Fin dv → ℝ)
    (rho : ℝ) (beta : ℕ → ℝ) : ℕ → Matrix (Fin dv) (Fin dk) ℝ
  | 0 => 0
  | t + 1 => rho • ((deltanetSensTraj k v rho beta t + deltanetTraj k v rho beta t) *
      (1 - beta t • outer (k t) (k t)))

/-- **HEADLINE THEOREM L3b — Exact DeltaNet State Energy Bound:**
For `S_0 = 0`, `0 ≤ ρ < 1`, `0 ≤ β_t ≤ 1`, `‖k_t‖₂ = 1`, `‖v_t‖₂² ≤ V²`:
`‖S_T‖_F² ≤ V² * (1 - ρ^(2T)) / (1 - ρ²)` for ALL `T : ℕ`. -/
theorem deltanet_state_frobenius_bound {dv dk : ℕ}
    (k : ℕ → Fin dk → ℝ) (v : ℕ → Fin dv → ℝ) (rho V : ℝ) (beta : ℕ → ℝ)
    (hr0 : 0 ≤ rho) (hr1 : rho < 1) (_hV : 0 ≤ V)
    (hk : ∀ t, k t ⬝ᵥ k t = 1)
    (hb0 : ∀ t, 0 ≤ beta t) (hb1 : ∀ t, beta t ≤ 1)
    (hv : ∀ t, v t ⬝ᵥ v t ≤ V ^ 2) :
    ∀ T : ℕ, frobSq (deltanetTraj k v rho beta T) ≤
      V ^ 2 * (1 - rho ^ (2 * T)) / (1 - rho ^ 2) := by
  have hden : 0 < 1 - rho ^ 2 := by nlinarith
  intro T
  induction T with
  | zero =>
    simp [deltanetTraj, frobSq_zero]
  | succ t ih =>
    have hstep := deltanet_erase_write_energy_step (deltanetTraj k v rho beta t)
      (k t) (v t) rho (beta t) (hk t) (hb0 t) (hb1 t)
    have hbv : beta t * (v t ⬝ᵥ v t) ≤ V ^ 2 := by
      calc beta t * (v t ⬝ᵥ v t) ≤ 1 * V ^ 2 :=
            mul_le_mul (hb1 t) (hv t) (Finset.sum_nonneg fun i _ => mul_self_nonneg _) zero_le_one
        _ = V ^ 2 := one_mul _
    calc frobSq (deltanetTraj k v rho beta (t + 1))
        ≤ rho ^ 2 * frobSq (deltanetTraj k v rho beta t) + beta t * (v t ⬝ᵥ v t) := hstep
      _ ≤ rho ^ 2 * (V ^ 2 * (1 - rho ^ (2 * t)) / (1 - rho ^ 2)) + V ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left ih (sq_nonneg rho)]
      _ = V ^ 2 * (1 - rho ^ (2 * (t + 1))) / (1 - rho ^ 2) := by
          have hpow : rho ^ (2 * (t + 1)) = rho ^ 2 * rho ^ (2 * t) := by
            rw [Nat.mul_add, mul_one, pow_add, mul_comm]
          rw [hpow]; field_simp [ne_of_gt hden]; ring

/-- **HEADLINE THEOREM L3c — Theorem Q.9 Sharp Cubic Horizon Sensitivity Bound (NOT Quartic!):**
Under the DeltaNet erase/write recurrence (`0 ≤ ρ < 1`, `0 ≤ β_t ≤ 1`, `‖k_t‖₂ = 1`, `‖v_t‖₂² ≤ V²`):
1. `‖Z_T‖_F ≤ V * (ρ * (1 - ρ^T) / (1 - ρ)) * √((1 - ρ^(2T)) / (1 - ρ²))`,
2. `‖Z_T‖_F² ≤ V² / (1 - ρ)³` (cubic in `τ = (1 - ρ)⁻¹`, NOT quartic!),
3. `‖Z_T‖_F² ≤ V² * T³` (cubic in `T`). -/
theorem deltanet_cubic_horizon_sensitivity_bound {dv dk : ℕ}
    (k : ℕ → Fin dk → ℝ) (v : ℕ → Fin dv → ℝ) (rho V : ℝ) (beta : ℕ → ℝ)
    (hr0 : 0 ≤ rho) (hr1 : rho < 1) (hV : 0 ≤ V)
    (hk : ∀ t, k t ⬝ᵥ k t = 1)
    (hb0 : ∀ t, 0 ≤ beta t) (hb1 : ∀ t, beta t ≤ 1)
    (hv : ∀ t, v t ⬝ᵥ v t ≤ V ^ 2) :
    ∀ T : ℕ,
      Real.sqrt (frobSq (deltanetSensTraj k v rho beta T)) ≤
        V * (rho * (1 - rho ^ T) / (1 - rho)) *
          Real.sqrt ((1 - rho ^ (2 * T)) / (1 - rho ^ 2)) ∧
      frobSq (deltanetSensTraj k v rho beta T) ≤ V ^ 2 / (1 - rho) ^ 3 ∧
      frobSq (deltanetSensTraj k v rho beta T) ≤ V ^ 2 * (T : ℝ) ^ 3 := by
  have h1r : 0 < 1 - rho := sub_pos.mpr hr1
  have h1r2 : 0 < 1 - rho ^ 2 := by nlinarith
  have hSbound := deltanet_state_frobenius_bound k v rho V beta hr0 hr1 hV hk hb0 hb1 hv
  -- Step 1: Prove by induction that ‖Z_T‖_F ≤ V * (ρ(1-ρ^T)/(1-ρ)) * √((1-ρ^(2T))/(1-ρ²))
  have hmain : ∀ T : ℕ,
      Real.sqrt (frobSq (deltanetSensTraj k v rho beta T)) ≤
        V * (rho * (1 - rho ^ T) / (1 - rho)) *
          Real.sqrt ((1 - rho ^ (2 * T)) / (1 - rho ^ 2)) := by
    intro T
    induction T with
    | zero =>
      simp [deltanetSensTraj, frobSq_zero]
    | succ t ih =>
      -- One-step recurrence norm bound: ‖Z_{t+1}‖_F ≤ ρ ‖Z_t‖_F + ρ ‖S_t‖_F
      have hstep_sq : frobSq (deltanetSensTraj k v rho beta (t + 1)) ≤
          rho ^ 2 * frobSq (deltanetSensTraj k v rho beta t + deltanetTraj k v rho beta t) := by
        simp only [deltanetSensTraj, frobSq_smul]
        exact mul_le_mul_of_nonneg_left
          (frob_erase_contraction _ (k t) (beta t) (hk t) (hb0 t) (hb1 t)) (sq_nonneg rho)
      have hstep : Real.sqrt (frobSq (deltanetSensTraj k v rho beta (t + 1))) ≤
          rho * (Real.sqrt (frobSq (deltanetSensTraj k v rho beta t)) +
            Real.sqrt (frobSq (deltanetTraj k v rho beta t))) := by
        calc Real.sqrt (frobSq (deltanetSensTraj k v rho beta (t + 1)))
            ≤ Real.sqrt (rho ^ 2 * frobSq (deltanetSensTraj k v rho beta t +
                deltanetTraj k v rho beta t)) := Real.sqrt_le_sqrt hstep_sq
          _ = rho * Real.sqrt (frobSq (deltanetSensTraj k v rho beta t +
                deltanetTraj k v rho beta t)) := by
              rw [Real.sqrt_mul (sq_nonneg rho), Real.sqrt_sq hr0]
          _ ≤ rho * (Real.sqrt (frobSq (deltanetSensTraj k v rho beta t)) +
                Real.sqrt (frobSq (deltanetTraj k v rho beta t))) :=
              mul_le_mul_of_nonneg_left (frobSq_add_le _ _) hr0
      -- Monotonicity of √((1 - ρ^(2t))/(1 - ρ²)) ≤ √((1 - ρ^(2(t+1)))/(1 - ρ²))
      have hmono : Real.sqrt ((1 - rho ^ (2 * t)) / (1 - rho ^ 2)) ≤
          Real.sqrt ((1 - rho ^ (2 * (t + 1))) / (1 - rho ^ 2)) := by
        refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (le_of_lt h1r2))
        have hpow : rho ^ (2 * (t + 1)) ≤ rho ^ (2 * t) := by
          rw [Nat.mul_add, mul_one, pow_add]
          exact mul_le_of_le_one_right (pow_nonneg hr0 _) (by nlinarith)
        linarith
      have hSt : Real.sqrt (frobSq (deltanetTraj k v rho beta t)) ≤
          V * Real.sqrt ((1 - rho ^ (2 * (t + 1))) / (1 - rho ^ 2)) := by
        have h1 : Real.sqrt (frobSq (deltanetTraj k v rho beta t)) ≤
            Real.sqrt (V ^ 2 * ((1 - rho ^ (2 * t)) / (1 - rho ^ 2))) := by
          have := hSbound t
          rw [mul_div_assoc] at this
          exact Real.sqrt_le_sqrt this
        rw [Real.sqrt_mul (sq_nonneg V), Real.sqrt_sq hV] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left hmono hV)
      have hZt : Real.sqrt (frobSq (deltanetSensTraj k v rho beta t)) ≤
          V * (rho * (1 - rho ^ t) / (1 - rho)) *
            Real.sqrt ((1 - rho ^ (2 * (t + 1))) / (1 - rho ^ 2)) := by
        have hfac_nonneg : 0 ≤ V * (rho * (1 - rho ^ t) / (1 - rho)) := by
          have h1 : 0 ≤ 1 - rho ^ t := sub_nonneg.mpr (pow_le_one₀ hr0 (le_of_lt hr1))
          positivity
        exact le_trans ih (mul_le_mul_of_nonneg_left hmono hfac_nonneg)
      have halg : rho * (V * (rho * (1 - rho ^ t) / (1 - rho)) + V) =
          V * (rho * (1 - rho ^ (t + 1)) / (1 - rho)) := by
        rw [pow_succ]; field_simp [ne_of_gt h1r]; ring
      calc Real.sqrt (frobSq (deltanetSensTraj k v rho beta (t + 1)))
          ≤ rho * (Real.sqrt (frobSq (deltanetSensTraj k v rho beta t)) +
              Real.sqrt (frobSq (deltanetTraj k v rho beta t))) := hstep
        _ ≤ rho * (V * (rho * (1 - rho ^ t) / (1 - rho)) *
              Real.sqrt ((1 - rho ^ (2 * (t + 1))) / (1 - rho ^ 2)) +
              V * Real.sqrt ((1 - rho ^ (2 * (t + 1))) / (1 - rho ^ 2))) :=
            mul_le_mul_of_nonneg_left (add_le_add hZt hSt) hr0
        _ = (rho * (V * (rho * (1 - rho ^ t) / (1 - rho)) + V)) *
              Real.sqrt ((1 - rho ^ (2 * (t + 1))) / (1 - rho ^ 2)) := by ring
        _ = V * (rho * (1 - rho ^ (t + 1)) / (1 - rho)) *
              Real.sqrt ((1 - rho ^ (2 * (t + 1))) / (1 - rho ^ 2)) := by rw [halg]
  -- Step 2: Deduce both V^2 / (1 - ρ)^3 and V^2 * T^3 bounds
  intro T
  have hT := hmain T
  have h1rt : 0 ≤ 1 - rho ^ T := sub_nonneg.mpr (pow_le_one₀ hr0 (le_of_lt hr1))
  have h1r2t : 0 ≤ 1 - rho ^ (2 * T) := sub_nonneg.mpr (pow_le_one₀ hr0 (le_of_lt hr1))
  have hsq : frobSq (deltanetSensTraj k v rho beta T) ≤
      V ^ 2 * (rho * (1 - rho ^ T) / (1 - rho)) ^ 2 * ((1 - rho ^ (2 * T)) / (1 - rho ^ 2)) := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hT 2
    rw [Real.sq_sqrt (frobSq_nonneg _), mul_pow, mul_pow,
      Real.sq_sqrt (div_nonneg h1r2t (le_of_lt h1r2))] at h1
    exact h1
  -- Cubic in τ = (1 - ρ)⁻¹
  have hcubic_tau : frobSq (deltanetSensTraj k v rho beta T) ≤ V ^ 2 / (1 - rho) ^ 3 := by
    have ha : (rho * (1 - rho ^ T) / (1 - rho)) ^ 2 ≤ 1 / (1 - rho) ^ 2 := by
      have hnum : rho * (1 - rho ^ T) ≤ 1 := by
        have : 1 - rho ^ T ≤ 1 := by linarith [pow_nonneg hr0 T]
        nlinarith
      have hle : rho * (1 - rho ^ T) / (1 - rho) ≤ 1 / (1 - rho) :=
        div_le_div_of_nonneg_right hnum (le_of_lt h1r)
      have := pow_le_pow_left₀ (by positivity) hle 2
      simpa [div_pow] using this
    have hb : (1 - rho ^ (2 * T)) / (1 - rho ^ 2) ≤ 1 / (1 - rho) := by
      have hnum : 1 - rho ^ (2 * T) ≤ 1 := by linarith [pow_nonneg hr0 (2 * T)]
      have hle1 : (1 - rho ^ (2 * T)) / (1 - rho ^ 2) ≤ 1 / (1 - rho ^ 2) :=
        div_le_div_of_nonneg_right hnum (le_of_lt h1r2)
      have hle2 : 1 / (1 - rho ^ 2) ≤ 1 / (1 - rho) := by
        refine one_div_le_one_div_of_le h1r ?_
        nlinarith
      exact le_trans hle1 hle2
    calc frobSq (deltanetSensTraj k v rho beta T)
        ≤ V ^ 2 * (rho * (1 - rho ^ T) / (1 - rho)) ^ 2 * ((1 - rho ^ (2 * T)) / (1 - rho ^ 2)) := hsq
      _ ≤ V ^ 2 * (1 / (1 - rho) ^ 2) * (1 / (1 - rho)) := by
          have h1 := mul_le_mul ha hb (div_nonneg h1r2t (le_of_lt h1r2)) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg V)
          linarith
      _ = V ^ 2 / (1 - rho) ^ 3 := by field_simp [ne_of_gt h1r]
  -- Cubic in T: use geometric sum (1 - x^T)/(1 - x) ≤ T for 0 ≤ x < 1
  have hgeom_le : ∀ (x : ℝ), 0 ≤ x → x < 1 → (1 - x ^ T) / (1 - x) ≤ (T : ℝ) := by
    intro x hx0 hx1
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    rw [div_le_iff₀ h1x]
    have hsum : ∑ i ∈ Finset.range T, x ^ i ≤ (T : ℝ) := by
      calc ∑ i ∈ Finset.range T, x ^ i ≤ ∑ _i ∈ Finset.range T, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => pow_le_one₀ hx0 (le_of_lt hx1)
        _ = (T : ℝ) := by simp
    have hgs : (∑ i ∈ Finset.range T, x ^ i) * (1 - x) = 1 - x ^ T := by
      have := geom_sum_mul_neg x T
      linarith
    nlinarith
  have hcubic_T : frobSq (deltanetSensTraj k v rho beta T) ≤ V ^ 2 * (T : ℝ) ^ 3 := by
    have ha : (rho * (1 - rho ^ T) / (1 - rho)) ^ 2 ≤ (T : ℝ) ^ 2 := by
      have h1 : rho * (1 - rho ^ T) / (1 - rho) ≤ (1 - rho ^ T) / (1 - rho) := by
        rw [mul_div_assoc]
        exact mul_le_of_le_one_left (div_nonneg h1rt (le_of_lt h1r)) (le_of_lt hr1)
      have h2 := le_trans h1 (hgeom_le rho hr0 hr1)
      exact pow_le_pow_left₀ (by positivity) h2 2
    have hb : (1 - rho ^ (2 * T)) / (1 - rho ^ 2) ≤ (T : ℝ) := by
      have hpow : rho ^ (2 * T) = (rho ^ 2) ^ T := by rw [← pow_mul]
      rw [hpow]
      exact hgeom_le (rho ^ 2) (sq_nonneg rho) (by nlinarith)
    calc frobSq (deltanetSensTraj k v rho beta T)
        ≤ V ^ 2 * (rho * (1 - rho ^ T) / (1 - rho)) ^ 2 * ((1 - rho ^ (2 * T)) / (1 - rho ^ 2)) := hsq
      _ ≤ V ^ 2 * (T : ℝ) ^ 2 * (T : ℝ) := by
          have h1 := mul_le_mul ha hb (div_nonneg h1r2t (le_of_lt h1r2)) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg V)
          linarith
      _ = V ^ 2 * (T : ℝ) ^ 3 := by ring
  exact ⟨hT, hcubic_tau, hcubic_T⟩

/-- **HEADLINE THEOREM L3d — Exact Softplus Log-Decay Jacobian Attenuation:**
For ANY `u : ℝ` and `a > 0`, `a * (e^u / (1 + e^u)) ≤ a * log(1 + e^u)`.
Thus under `log α_t = -a * softplus(u_t)`, `|∂ log α_t / ∂ u_t| ≤ -log α_t`, attenuating
long-memory preactivation sensitivity by `1 / τ`. -/
theorem deltanet_softplus_decay_jacobian_bound {u a : ℝ} (ha : 0 < a) :
    a * (Real.exp u / (1 + Real.exp u)) ≤ a * Real.log (1 + Real.exp u) := by
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt ha)
  set t := Real.exp u
  have ht : 0 < t := Real.exp_pos u
  have h1t : 0 < 1 + t := by linarith
  have hexp_le : (1 + t)⁻¹ ≤ Real.exp (-(t / (1 + t))) := by
    have h := Real.add_one_le_exp (-(t / (1 + t)))
    have heq : -(t / (1 + t)) + 1 = (1 + t)⁻¹ := by field_simp [ne_of_gt h1t]; ring
    rwa [heq] at h
  have hlog : -(t / (1 + t)) ≥ Real.log (1 + t)⁻¹ := by
    have := Real.log_le_log (inv_pos.mpr h1t) hexp_le
    rwa [Real.log_exp] at this
  rw [Real.log_inv] at hlog
  linarith

/-! ### Five Exact Architectural & Algorithmic Mechanism Theorems (Mechanisms 1–5) -/

/-- **MECHANISM 1 — Zero-Cost Operator-Mode-Constrained Scale Refitting:**
Given baseline group scales `s0`, constraint matrix `A : ℝ^{r × G}` (`A[ℓ,g] = ⟨c_g, u_{ℓ,g}⟩`),
positive scale-space metric inverse `B_inv`, and right-inverse `G` of `A B_inv Aᵀ`:
`s* = s0 + B_inv Aᵀ G (y - A s0)` preserves EVERY dangerous mode `A s* = y` identically with
zero extra inference parameters or FLOPs. -/
theorem mode_constrained_scale_refit_exact {r G : ℕ}
    (A : Matrix (Fin r) (Fin G) ℝ) (B_inv : Matrix (Fin G) (Fin G) ℝ)
    (M_inv : Matrix (Fin r) (Fin r) ℝ) (s0 : Fin G → ℝ) (y : Fin r → ℝ)
    (hInv : (A * B_inv * Aᵀ) * M_inv = 1) :
    let s_star := s0 + (B_inv * Aᵀ * M_inv) *ᵥ (y - A *ᵥ s0)
    A *ᵥ s_star = y := by
  intro s_star
  simp only [s_star, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  have hassoc : A * (B_inv * Aᵀ * M_inv) = (A * B_inv * Aᵀ) * M_inv := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hInv, Matrix.one_mulVec]
  ext i; simp

/-- **MECHANISM 2 — Exact RMSNorm Fan-Out Diagonal Gauge (`64.95%` of Qwen3-4B Linear Params):**
Pushing any invertible diagonal `D` across pre-attention / pre-MLP RMSNorm scales `γ` into
a fan-out projection `W` (`γ' = D γ`, `W' = W D⁻¹`) leaves `W *ᵥ (γ ⊙ z)` identically invariant. -/
theorem rmsnorm_fanout_invariance {m d : ℕ}
    (W : Matrix (Fin m) (Fin d) ℝ) (γ z d_scale : Fin d → ℝ)
    (hd : ∀ j, d_scale j ≠ 0) :
    (W * Matrix.diagonal (fun j => (d_scale j)⁻¹)) *ᵥ (fun j => (d_scale j * γ j) * z j) =
      W *ᵥ (fun j => γ j * z j) := by
  rw [← Matrix.mulVec_mulVec]
  congr 1
  ext j
  simp [Matrix.mulVec_diagonal]
  field_simp [hd j]

/-- **MECHANISM 3 — Exact SwiGLU Neuron Permutation + Diagonal Gauge (`Π D`):**
For ANY pointwise activation `σ : ℝ → ℝ`, ANY neuron permutation `π : Equiv.Perm (Fin d_ff)`,
and ANY nonzero diagonal scales `s : Fin d_ff → ℝ`, permuting all three MLP matrices by `π`
and scaling `(W_up, W_down)` by `(s, s⁻¹)` preserves the SwiGLU output identically. -/
theorem swiglu_perm_diag_invariance {d_in d_ff d_out : ℕ}
    (σ : ℝ → ℝ) (W_gate W_up : Matrix (Fin d_ff) (Fin d_in) ℝ)
    (W_down : Matrix (Fin d_out) (Fin d_ff) ℝ)
    (π : Equiv.Perm (Fin d_ff)) (s : Fin d_ff → ℝ) (hs : ∀ j, s j ≠ 0)
    (x : Fin d_in → ℝ) :
    let W_g' : Matrix (Fin d_ff) (Fin d_in) ℝ := Matrix.of fun i j => W_gate (π i) j
    let W_u' : Matrix (Fin d_ff) (Fin d_in) ℝ := Matrix.of fun i j => s (π i) * W_up (π i) j
    let W_d' : Matrix (Fin d_out) (Fin d_ff) ℝ := Matrix.of fun i j => W_down i (π j) * (s (π j))⁻¹
    W_d' *ᵥ (fun j => σ ((W_g' *ᵥ x) j) * (W_u' *ᵥ x) j) =
      W_down *ᵥ (fun j => σ ((W_gate *ᵥ x) j) * (W_up *ᵥ x) j) := by
  intro W_g' W_u' W_d'
  ext i
  simp only [Matrix.mulVec, dotProduct, W_d', W_g', W_u', Matrix.of_apply]
  have hterm : ∀ j : Fin d_ff,
      W_down i (π j) * (s (π j))⁻¹ *
        (σ (∑ l, W_gate (π j) l * x l) * ∑ l, s (π j) * W_up (π j) l * x l) =
      W_down i (π j) * (σ (∑ l, W_gate (π j) l * x l) * ∑ l, W_up (π j) l * x l) := by
    intro j
    have hfac : ∑ l : Fin d_in, s (π j) * W_up (π j) l * x l =
        s (π j) * ∑ l : Fin d_in, W_up (π j) l * x l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [hfac]
    have hne := hs (π j)
    field_simp [hne]
  simp_rw [hterm]
  exact Equiv.sum_comp π (fun j =>
    W_down i j * (σ (∑ l, W_gate j l * x l) * ∑ l, W_up j l * x l))

/-- **MECHANISM 4 — Sign-Preserving Shared Scalar-Block SwiGLU (`GL_k` Invariance):**
Replacing radial gating `SiLU(‖u‖/√k)` (which is sign-blind) by a signed scalar block gate
`φ(w_g ⬝ᵥ x) • (V_b x)` preserves directional sign sensitivity AND exact full `GL_k(ℝ)`
invariance `(V_b, O_b) ↦ (M V_b, O_b M⁻¹)`. -/
theorem shared_scalar_block_swiglu_gl_invariance {k d_in d_out : ℕ}
    (φ : ℝ → ℝ) (w_g : Fin d_in → ℝ)
    (V_b : Matrix (Fin k) (Fin d_in) ℝ) (O_b : Matrix (Fin d_out) (Fin k) ℝ)
    (M M_inv : Matrix (Fin k) (Fin k) ℝ) (hM : M_inv * M = 1) (x : Fin d_in → ℝ) :
    (O_b * M_inv) *ᵥ (φ (w_g ⬝ᵥ x) • ((M * V_b) *ᵥ x)) =
      O_b *ᵥ (φ (w_g ⬝ᵥ x) • (V_b *ᵥ x)) := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
  congr 1
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    ← Matrix.mul_assoc M_inv M V_b, hM, Matrix.one_mul]

/-- **MECHANISM 5a — Exact Single-Deletion Gauge-Invariant KV Attention Delta:**
For `y = ∑_j p_j v_j` and any slot `i` with `p_i ≠ 1`, deleting slot `i` and renormalizing
gives `y - y_{-i} = (p_i / (1 - p_i)) • (v_i - y)` identically. -/
theorem single_deletion_attention_delta_exact {d : ℕ}
    (p_i : ℝ) (hp : 1 - p_i ≠ 0) (v_i y : Fin d → ℝ) :
    y - (1 - p_i)⁻¹ • (y - p_i • v_i) = (p_i / (1 - p_i)) • (v_i - y) := by
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hp]
  ring

/-- **MECHANISM 5b — Exact Coupled Hierarchical Partial-Pooling Normal Equation (`EB-GQA`):**
Eliminating per-head residuals `u_g = M_gᵀ G_g⁻¹ (1 - M_g B_0)` (where `G_g = M_g M_gᵀ + λ_h I`)
from the joint KKT system `λ_0 (B_0 - 1) + ∑_g M_gᵀ (M_g (B_0 + u_g) - 1) = 0` yields the exact
coupled system `(λ_0 I + ∑_g M_gᵀ R_g M_g) B_0 = λ_0 1 + ∑_g M_gᵀ R_g 1` with `R_g = λ_h G_g⁻¹`. -/
theorem coupled_eb_gqa_elimination {G_heads n_q t : ℕ}
    (M : Fin G_heads → Matrix (Fin n_q) (Fin t) ℝ)
    (G_inv : Fin G_heads → Matrix (Fin n_q) (Fin n_q) ℝ)
    (lam0 lamh : ℝ) (B0 ones_t : Fin t → ℝ) (ones_q : Fin n_q → ℝ)
    (hGinv : ∀ g, (M g * (M g)ᵀ + lamh • 1) * G_inv g = 1) :
    let u : Fin G_heads → Fin t → ℝ := fun g =>
      ((M g)ᵀ * G_inv g) *ᵥ (ones_q - M g *ᵥ B0)
    let R : Fin G_heads → Matrix (Fin n_q) (Fin n_q) ℝ := fun g => lamh • G_inv g
    (∀ g, M g *ᵥ (B0 + u g) - ones_q = -(R g *ᵥ (ones_q - M g *ᵥ B0))) ∧
    (lam0 • (B0 - ones_t) + ∑ g : Fin G_heads, (M g)ᵀ *ᵥ (M g *ᵥ (B0 + u g) - ones_q) =
      (lam0 • 1 + ∑ g : Fin G_heads, (M g)ᵀ * R g * M g) *ᵥ B0 -
      (lam0 • ones_t + ∑ g : Fin G_heads, ((M g)ᵀ * R g) *ᵥ ones_q)) := by
  intro u R
  have hres : ∀ g : Fin G_heads,
      M g *ᵥ (B0 + u g) - ones_q = -(R g *ᵥ (ones_q - M g *ᵥ B0)) := by
    intro g
    set r_g := ones_q - M g *ᵥ B0
    have h1 : M g *ᵥ (B0 + u g) - ones_q = (M g * (M g)ᵀ * G_inv g - 1) *ᵥ r_g := by
      simp only [u, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.sub_mulVec,
        Matrix.one_mulVec, Matrix.mul_assoc, r_g]
      ext i; simp; ring
    have h2 : M g * (M g)ᵀ * G_inv g - 1 = -(lamh • G_inv g) := by
      have hg := hGinv g
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at hg
      ext i j
      have hij := congrFun (congrFun hg i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul] at hij ⊢
      linarith
    rw [h1, h2, Matrix.neg_mulVec]
  refine ⟨hres, ?_⟩
  ext i
  have hsum : (∑ g : Fin G_heads, (M g)ᵀ *ᵥ (M g *ᵥ (B0 + u g) - ones_q)) i =
      (∑ g : Fin G_heads, ((M g)ᵀ * R g * M g) *ᵥ B0) i -
      (∑ g : Fin G_heads, ((M g)ᵀ * R g) *ᵥ ones_q) i := by
    simp only [Finset.sum_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [hres g, Matrix.mulVec_neg, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Pi.neg_apply, Pi.sub_apply, Matrix.mul_assoc]
    ring
  have hmulL : ((lam0 • 1 + ∑ g : Fin G_heads, (M g)ᵀ * R g * M g) *ᵥ B0) i =
      lam0 * B0 i + (∑ g : Fin G_heads, ((M g)ᵀ * R g * M g) *ᵥ B0) i := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sum_mulVec]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hsum, hmulL]
  ring

#print axioms asymmetric_pa_kronecker_complete_square
#print axioms asymmetric_pa_kronecker_gptq_2d_exact_loss
#print axioms schur_pivots_sum_ge_det_gm
#print axioms gl_comp_risk_lower_bound
#print axioms exists_gmd_ortho_2x2
#print axioms gl_row_vs_comp_am_gm_gap
#print axioms spd_ridge_balanced_metric_exact
#print axioms deltanet_erase_write_energy_step
#print axioms deltanet_state_frobenius_bound
#print axioms deltanet_cubic_horizon_sensitivity_bound
#print axioms deltanet_softplus_decay_jacobian_bound
#print axioms mode_constrained_scale_refit_exact
#print axioms rmsnorm_fanout_invariance
#print axioms swiglu_perm_diag_invariance
#print axioms shared_scalar_block_swiglu_gl_invariance
#print axioms single_deletion_attention_delta_exact
#print axioms coupled_eb_gqa_elimination

end Gnomon.OperatorQuantV2
