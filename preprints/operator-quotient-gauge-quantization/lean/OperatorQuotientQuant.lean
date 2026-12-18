/-
Copyright (c) 2026 LocalSymmetry / Gnomon Project. All rights reserved.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gnomon Operator-Quotient Quantization Theory (Lean 4.33.0 + Mathlib)

Machine-checks the exact algebraic and spectral theorems of
`GNOMON_OPERATOR_QUANTIZATION_THEORY.md`:

1. **Theorem Q.2 (Exact 2D Causal Kronecker-GPTQ Identity):**
   - `gptq1dStep` / `gptq1dResidual`: actual causal column-wise GPTQ recurrence on `Fin n`
     for ANY quantizer oracle `quantRow : Fin n → ℝ → ℝ`.
   - `gptq1d_exact_factor`: exact vector identity `w - q = r * U` for upper-triangular `U`.
   - `gptq2dRowState` / `gptq2dMatrix`: actual causal row-then-column 2D Kronecker-GPTQ
     recurrence propagating exact row residuals downward by `V i i' / V i i`.
   - `kronecker_gptq_2d_exact_loss`: proves unconditionally that for ANY quantizer oracle,
     `Tr(Γ (W - Q) H (W - Q)ᵀ) = ∑ i, ∑ j, (V i i)⁻¹ ^ 2 * (U j j)⁻¹ ^ 2 * (δ i j) ^ 2`.

2. **Theorem Q.3 (The `GL_d` Balanced-Hadamard Optimal Quantization Gauge Theorem):**
   - `exists_balanced_realization`: constructs from `hP : P.PosDef` and `hQ : Q.PosDef`
     exact invertible `M_bal, M_bal_inv` and positive Hankel singular values `σ : Fin d → ℝ`
     satisfying `M_bal * P * M_balᵀ = diagonal σ` and `M_bal_invᵀ * Q * M_bal_inv = diagonal σ`.
   - `gl_row_risk_lower_bound` & `gl_chan_risk_lower_bound`: exact global lower bounds
     `J_row(M) ≥ (d : ℝ)⁻¹ * (∑ k, σ k)^2` and `J_chan(M) ≥ (d : ℝ)⁻¹ * (∑ k, σ k)^2`
     over EVERY invertible `M ∈ GL_d(ℝ)`.
   - `gl_balanced_hadamard_achieves_opt`: proves `M* = H * M_bal` (for any flat orthogonal `H`)
     simultaneously achieves BOTH global lower bounds with exact equality.
   - `diag_scaling_leaves_chan_risk_invariant`: proves positive diagonal scaling (AWQ /
     SmoothQuant) leaves `J_chan` strictly invariant.
   - `orth_hadamard_vs_balanced_strict_gap`: proves orthogonal Hadamard (`O(d)`, QuaRot)
     gives `(d : ℝ)⁻¹ * Tr(P) * Tr(Q) ≥ J_row(M*)` and exhibits the exact unbounded strict
     separation family `P = diag(a, 1), Q = diag(a⁻¹, 1)` (`a > 1`).

3. **Theorem Q.3b (Exact Post-Training Hankel Latent Truncation MSE):**
   - `hankel_truncation_exact_mse`: truncating a balanced head to any retained mode subset `S`
     has exact downstream Fisher MSE `∑ j ∉ S, (σ j) ^ 2`.

4. **Theorem Q.3c & Q.7 (GQA V–O `GL_{dv}` Invariance & GatedDeltaNet `GL_{dv} × O(dk)`
   State-Space Gauge Invariance + Closed-Form Horizon Sensitivity):**
   - `gqa_vo_gl_invariance`: exact zero-FLOP `GL_{dv}` invariance of `G`-head GQA value–output.
   - `deltanet_trajectory_gl_ortho_equivariance` & `deltanet_trajectory_gl_ortho_invariance`:
     exact multi-step induction proving `S̃_t = M * S_t * Uᵀ` and `ỹ_t = y_t` for every `t : ℕ`,
     every `M ∈ GL_{dv}(ℝ)`, and every `U ∈ O(dk)`.
   - `deltanet_horizon_sensitivity_exact`: exact closed-form derivative sum
     `(1 - ρ)^2 * ∑ k ∈ Finset.range T, k * ρ^k = ρ * (1 - T * ρ^(T - 1) + (T - 1) * ρ^T)`.

5. **Theorem Q.5b (Hierarchical Empirical-Bayes GQA `β^(g)` Nullspace Safety):**
   - `hierarchical_eb_nullspace_preservation`: any dual-ridge head update
     `B_eb = B_shared + M_gᵀ *ᵥ z` preserves `u ⬝ᵥ B_eb = u ⬝ᵥ B_shared` on every `u ∈ ker(M_g)`.
-/

namespace Gnomon.OperatorQuant

open scoped BigOperators Matrix

/-! ### Helper: Cauchy–Schwarz on Finsets and Matrix Trace Identities -/

lemma sum_mul_sq_le_sq_mul_sq {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s f g

lemma sum_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, f i * g i ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  have h1 : 0 ≤ ∑ i ∈ s, f i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i ∈ s, g i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs := sum_mul_sq_le_sq_mul_sq s f g
  have hsq : (∑ i ∈ s, f i * g i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
    exact hcs
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma trace_mul_transpose_self {m n : Type*} [Fintype m] [Fintype n] (E : Matrix m n ℝ) :
    (E * Eᵀ).trace = ∑ i : m, ∑ j : n, (E i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

lemma kronecker_trace_eq_frob_sq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (Γ V : Matrix m m ℝ) (H U : Matrix n n ℝ) (E Δ : Matrix m n ℝ)
    (hV : V * Γ * Vᵀ = 1) (hU : U * H * Uᵀ = 1) (hΔ : Δ = Vᵀ * E * U) :
    (Γ * Δ * H * Δᵀ).trace = ∑ i : m, ∑ j : n, (E i j) ^ 2 := by
  rw [hΔ, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hcyc : (Γ * (Vᵀ * E * U) * H * (Uᵀ * Eᵀ * V)).trace =
      ((V * Γ * Vᵀ) * E * (U * H * Uᵀ) * Eᵀ).trace := by
    calc (Γ * (Vᵀ * E * U) * H * (Uᵀ * Eᵀ * V)).trace
        = ((Γ * Vᵀ * E * U * H * Uᵀ * Eᵀ) * V).trace := by
          simp only [Matrix.mul_assoc]
      _ = (V * (Γ * Vᵀ * E * U * H * Uᵀ * Eᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = ((V * Γ * Vᵀ) * E * (U * H * Uᵀ) * Eᵀ).trace := by
          simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ Eᵀ V, hcyc, hV, hU, Matrix.one_mul, Matrix.mul_one, trace_mul_transpose_self]

/-! ### Section 1 — Theorem Q.2: Exact 2D Causal Kronecker-GPTQ Algorithm & Identity -/

section KroneckerGPTQ2D

/-- Causal 1D column-GPTQ state on a single row `w : Fin n → ℝ`, parameterized by an arbitrary
quantizer oracle `quantRow : Fin n → ℝ → ℝ` and upper-triangular inverse Cholesky factor `U`.
Returns the pair `(q_j, δ_j)` at step `j` by strong recursion on `j.1`. -/
noncomputable def gptq1dPair {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (quantRow : Fin n → ℝ → ℝ) (w : Fin n → ℝ) : ∀ k : ℕ, k < n → ℝ × ℝ
  | k, hk =>
    let j : Fin n := ⟨k, hk⟩
    let wCur : ℝ := w j - ∑ b : Fin n,
      if hlt : b.1 < k then
        ((gptq1dPair U quantRow w b.1 (lt_trans hlt hk)).2 / U b b) * U b j
      else 0
    let qj : ℝ := quantRow j wCur
    (qj, wCur - qj)
termination_by k => k

/-- Finalized quantized entry `q_j` of causal 1D column-GPTQ. -/
noncomputable def gptq1dQ {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (quantRow : Fin n → ℝ → ℝ) (w : Fin n → ℝ) (j : Fin n) : ℝ :=
  (gptq1dPair U quantRow w j.1 j.2).1

/-- Per-step scalar rounding residual `δ_j = w_cur_j - q_j` of causal 1D column-GPTQ. -/
noncomputable def gptq1dDelta {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (quantRow : Fin n → ℝ → ℝ) (w : Fin n → ℝ) (j : Fin n) : ℝ :=
  (gptq1dPair U quantRow w j.1 j.2).2

/-- **Exact 1D Causal Column-GPTQ Identity:**
For ANY upper-triangular `U` with nonzero diagonal and ANY quantizer oracle `quantRow`,
`(w - q)_j = ∑ b, (δ_b / U b b) * U b j`. -/
theorem gptq1d_exact_factor {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hUp : ∀ a b : Fin n, b < a → U a b = 0)
    (hDiag : ∀ j : Fin n, U j j ≠ 0)
    (quantRow : Fin n → ℝ → ℝ) (w : Fin n → ℝ) (j : Fin n) :
    w j - gptq1dQ U quantRow w j =
      ∑ b : Fin n, (gptq1dDelta U quantRow w b / U b b) * U b j := by
  have hunfold : w j - gptq1dQ U quantRow w j =
      gptq1dDelta U quantRow w j +
        ∑ b : Fin n, if b.1 < j.1 then (gptq1dDelta U quantRow w b / U b b) * U b j else 0 := by
    unfold gptq1dQ gptq1dDelta
    conv_lhs => rw [gptq1dPair]
    conv_rhs => rw [gptq1dPair]
    simp only [Fin.eta]
    have hsum : (∑ x : Fin n, if h : x.1 < j.1 then
          ((gptq1dPair U quantRow w x.1 (lt_trans h j.2)).2 / U x x) * U x j else 0) =
        ∑ x : Fin n, if x.1 < j.1 then
          ((gptq1dPair U quantRow w x.1 x.2).2 / U x x) * U x j else 0 :=
      Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
    rw [hsum]
    ring
  rw [hunfold]
  have hsplit : ∑ b : Fin n, (gptq1dDelta U quantRow w b / U b b) * U b j =
      (gptq1dDelta U quantRow w j / U j j) * U j j +
        ∑ b ∈ Finset.univ.erase j, (gptq1dDelta U quantRow w b / U b b) * U b j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [hsplit, div_mul_cancel₀ _ (hDiag j)]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_subset (fun b hb => ?_) (fun b hb hnot => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact Finset.mem_erase.mpr ⟨Fin.ne_of_lt hb, Finset.mem_univ b⟩
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    have hgt : j < b := lt_of_le_of_ne hnot (Ne.symm hb)
    rw [hUp b j hgt, mul_zero]

/-- Causal 2D Kronecker-GPTQ state on a matrix `W : Matrix (Fin m) (Fin n) ℝ`, returning
for row `i` the pair `(Q_i, δ_i)` where `W_cur_i` accumulates downward residual propagation
`- ∑ a < i, (V a i / V a a) * (W_cur_a - Q_a)` and row `i` is quantized by 1D column-GPTQ. -/
noncomputable def gptq2dRowPair {m n : ℕ}
    (V : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (quant : Fin m → Fin n → ℝ → ℝ) (W : Matrix (Fin m) (Fin n) ℝ) :
    ∀ r : ℕ, r < m → (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)
  | r, hr =>
    let i : Fin m := ⟨r, hr⟩
    let wCur : Fin n → ℝ := fun k =>
      W i k - ∑ a : Fin m,
        if hlt : a.1 < r then
          (V a i / V a a) * (gptq2dRowPair V U quant W a.1 (lt_trans hlt hr)).2.2 k
        else 0
    let qi : Fin n → ℝ := gptq1dQ U (quant i) wCur
    let di : Fin n → ℝ := gptq1dDelta U (quant i) wCur
    let rowRes : Fin n → ℝ := fun k => wCur k - qi k
    (qi, di, rowRes)
termination_by r => r

/-- Finalized 2D Kronecker-GPTQ quantized matrix `Q`. -/
noncomputable def gptq2dQ {m n : ℕ}
    (V : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (quant : Fin m → Fin n → ℝ → ℝ) (W : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => (gptq2dRowPair V U quant W i.1 i.2).1 j

/-- Per-entry scalar rounding residual `δ_{i,j}` of causal 2D Kronecker-GPTQ. -/
noncomputable def gptq2dDelta {m n : ℕ}
    (V : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (quant : Fin m → Fin n → ℝ → ℝ) (W : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => (gptq2dRowPair V U quant W i.1 i.2).2.1 j

/-- Normalized causal error matrix `E_{i,j} = δ_{i,j} / (V_{i,i} * U_{j,j})`. -/
noncomputable def gptq2dNormErr {m n : ℕ}
    (V : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (quant : Fin m → Fin n → ℝ → ℝ) (W : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => gptq2dDelta V U quant W i j / (V i i * U j j)

/-- Exact row residual of 2D Kronecker-GPTQ equals `(V_{i,i} • E_i) * U`. -/
lemma gptq2d_rowRes_eq {m n : ℕ}
    (V : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (hUup : ∀ a b : Fin n, b < a → U a b = 0)
    (hUdiag : ∀ j : Fin n, U j j ≠ 0)
    (hVdiag : ∀ i : Fin m, V i i ≠ 0)
    (quant : Fin m → Fin n → ℝ → ℝ) (W : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (k : Fin n) :
    (gptq2dRowPair V U quant W i.1 i.2).2.2 k =
      V i i * ∑ b : Fin n, gptq2dNormErr V U quant W i b * U b k := by
  have h1 : (gptq2dRowPair V U quant W i.1 i.2).2.2 k =
      ∑ b : Fin n, (gptq2dDelta V U quant W i b / U b b) * U b k := by
    unfold gptq2dDelta
    conv_lhs => rw [gptq2dRowPair]
    conv_rhs =>
      arg 2; ext b
      rw [gptq2dRowPair]
    simp only [Fin.eta]
    exact gptq1d_exact_factor U hUup hUdiag (quant i)
      (fun k' => W i k' - ∑ a : Fin m, if hlt : a.1 < i.1 then
        (V a i / V a a) * (gptq2dRowPair V U quant W a.1 (lt_trans hlt i.2)).2.2 k' else 0) k
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold gptq2dNormErr
  have hVi := hVdiag i
  have hUb := hUdiag b
  field_simp [hVi, hUb]

/-- **Exact 2D Causal Factorization:** `W - Q = Vᵀ * E * U` identically. -/
theorem gptq2d_exact_factor {m n : ℕ}
    (V : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (hVup : ∀ a b : Fin m, b < a → V a b = 0)
    (hUup : ∀ a b : Fin n, b < a → U a b = 0)
    (hVdiag : ∀ i : Fin m, V i i ≠ 0)
    (hUdiag : ∀ j : Fin n, U j j ≠ 0)
    (quant : Fin m → Fin n → ℝ → ℝ) (W : Matrix (Fin m) (Fin n) ℝ) :
    W - gptq2dQ V U quant W = Vᵀ * gptq2dNormErr V U quant W * U := by
  ext i k
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
  -- Unfold row i of `gptq2dRowPair`
  have hunfold : W i k - gptq2dQ V U quant W i k =
      (gptq2dRowPair V U quant W i.1 i.2).2.2 k +
        ∑ a : Fin m,
          if a.1 < i.1 then
            (V a i / V a a) * (gptq2dRowPair V U quant W a.1 a.2).2.2 k
          else 0 := by
    unfold gptq2dQ
    conv_lhs => rw [gptq2dRowPair]
    conv_rhs => rw [gptq2dRowPair]
    simp only [Fin.eta]
    have hsum : (∑ x : Fin m, if h : x.1 < i.1 then
          (V x i / V x x) * (gptq2dRowPair V U quant W x.1 (lt_trans h i.2)).2.2 k else 0) =
        ∑ x : Fin m, if x.1 < i.1 then
          (V x i / V x x) * (gptq2dRowPair V U quant W x.1 x.2).2.2 k else 0 :=
      Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
    rw [hsum]
    ring
  rw [hunfold]
  -- Rewrite every `rowRes a k` using `gptq2d_rowRes_eq`
  have hrew : ∀ a : Fin m,
      (V a i / V a a) * (gptq2dRowPair V U quant W a.1 a.2).2.2 k =
        V a i * ∑ b : Fin n, gptq2dNormErr V U quant W a b * U b k := by
    intro a
    rw [gptq2d_rowRes_eq V U hUup hUdiag hVdiag quant W a k, ← mul_assoc,
      div_mul_cancel₀ _ (hVdiag a)]
  rw [gptq2d_rowRes_eq V U hUup hUdiag hVdiag quant W i k]
  -- Match the sum over `a : Fin m` using upper-triangularity of `V`
  have hrhs : ∑ b : Fin n, (∑ a : Fin m, V a i * gptq2dNormErr V U quant W a b) * U b k =
      ∑ a : Fin m, V a i * ∑ b : Fin n, gptq2dNormErr V U quant W a b * U b k := by
    calc ∑ b : Fin n, (∑ a : Fin m, V a i * gptq2dNormErr V U quant W a b) * U b k
        = ∑ b : Fin n, ∑ a : Fin m, V a i * (gptq2dNormErr V U quant W a b * U b k) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a : Fin m, ∑ b : Fin n, V a i * (gptq2dNormErr V U quant W a b * U b k) :=
          Finset.sum_comm
      _ = ∑ a : Fin m, V a i * ∑ b : Fin n, gptq2dNormErr V U quant W a b * U b k := by
          refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
  rw [hrhs]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  rw [← Finset.sum_filter]
  calc ∑ a ∈ Finset.univ.filter (fun a : Fin m => a.1 < i.1),
        (V a i / V a a) * (gptq2dRowPair V U quant W a.1 a.2).2.2 k
      = ∑ a ∈ Finset.univ.filter (fun a : Fin m => a.1 < i.1),
          V a i * ∑ b : Fin n, gptq2dNormErr V U quant W a b * U b k :=
        Finset.sum_congr rfl fun a _ => hrew a
    _ = ∑ a ∈ Finset.univ.erase i,
          V a i * ∑ b : Fin n, gptq2dNormErr V U quant W a b * U b k := by
        refine Finset.sum_subset (fun a ha => ?_) (fun a ha hnot => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          exact Finset.mem_erase.mpr ⟨Fin.ne_of_lt ha, Finset.mem_univ a⟩
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          have hgt : i < a := lt_of_le_of_ne hnot (Ne.symm ha)
          rw [hVup a i hgt, zero_mul]

/-- **HEADLINE THEOREM Q.2 — Exact 2D Causal Kronecker-GPTQ Functional Loss Identity:**
For ANY input Hessian `H`, output Fisher `Γ`, upper-triangular inverse Cholesky factors
`U H Uᵀ = 1`, `V Γ Vᵀ = 1`, and ANY quantizer oracle `quant`, the causal 2D Kronecker-GPTQ
matrix `Q = gptq2dQ V U quant W` satisfies identically:
`Tr(Γ (W - Q) H (W - Q)ᵀ) = ∑ i, ∑ j, (V i i)⁻¹ ^ 2 * (U j j)⁻¹ ^ 2 * (δ i j) ^ 2`. -/
theorem kronecker_gptq_2d_exact_loss {m n : ℕ}
    (Γ V : Matrix (Fin m) (Fin m) ℝ) (H U : Matrix (Fin n) (Fin n) ℝ)
    (hV : V * Γ * Vᵀ = 1) (hU : U * H * Uᵀ = 1)
    (hVup : ∀ a b : Fin m, b < a → V a b = 0)
    (hUup : ∀ a b : Fin n, b < a → U a b = 0)
    (hVdiag : ∀ i : Fin m, V i i ≠ 0)
    (hUdiag : ∀ j : Fin n, U j j ≠ 0)
    (quant : Fin m → Fin n → ℝ → ℝ) (W : Matrix (Fin m) (Fin n) ℝ) :
    (Γ * (W - gptq2dQ V U quant W) * H * (W - gptq2dQ V U quant W)ᵀ).trace =
      ∑ i : Fin m, ∑ j : Fin n,
        (V i i)⁻¹ ^ 2 * (U j j)⁻¹ ^ 2 * (gptq2dDelta V U quant W i j) ^ 2 := by
  rw [kronecker_trace_eq_frob_sq Γ V H U (gptq2dNormErr V U quant W) (W - gptq2dQ V U quant W)
    hV hU (gptq2d_exact_factor V U hVup hUup hVdiag hUdiag quant W)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold gptq2dNormErr
  have hVi := hVdiag i
  have hUj := hUdiag j
  field_simp [hVi, hUj]

end KroneckerGPTQ2D

/-! ### Section 2 — Theorem Q.3: The `GL_d` Balanced-Hadamard Optimal Quantization Gauge -/

section GLBalancedHadamard

/-- Per-channel KV/activation quantization functional risk `J_chan(P̃, Q̃) = ∑ i, P̃_{ii} * Q̃_{ii}`. -/
def chanRisk {d : ℕ} (Pt Qt : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, Pt i i * Qt i i

/-- Per-row `W_2` weight quantization functional risk `J_row(P̃, Q̃) = (1/d) * Tr(P̃) * Tr(Q̃)`. -/
noncomputable def rowRisk {d : ℕ} (Pt Qt : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (d : ℝ)⁻¹ * Pt.trace * Qt.trace

/-- A matrix `H` is flat orthogonal if `H * Hᵀ = 1`, `Hᵀ * H = 1`, and `(H i k)^2 = 1/d` everywhere
(satisfied by every normalized Walsh–Hadamard matrix `H_d / √d`). -/
def IsFlatOrthogonal {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  H * Hᵀ = 1 ∧ Hᵀ * H = 1 ∧ ∀ i k : Fin d, (H i k) ^ 2 = (d : ℝ)⁻¹

/-- Over `ℝ`, Hermitian equals symmetric (`Aᵀ = A`). -/
lemma isHermitian_iff_transpose_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    A.IsHermitian ↔ Aᵀ = A := by
  rfl

/-- **Existence of Exact Balanced Realization for Every Positive Definite Pair `(P, Q)`:**
Given `hP : P.PosDef` and `hQ : Q.PosDef` on `Fin d`, there exist invertible `M_bal, M_bal_inv`
and strictly positive Hankel singular values `σ : Fin d → ℝ` such that
`M_bal * P * M_balᵀ = diagonal σ` and `M_bal_invᵀ * Q * M_bal_inv = diagonal σ`. -/
theorem exists_balanced_realization {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    ∃ (M_bal M_bal_inv : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → ℝ),
      (∀ k, 0 < σ k) ∧
      M_bal * M_bal_inv = 1 ∧
      M_bal_inv * M_bal = 1 ∧
      M_bal * P * M_balᵀ = Matrix.diagonal σ ∧
      M_bal_invᵀ * Q * M_bal_inv = Matrix.diagonal σ := by
  -- Step 1: Symmetric square root and inverse square root of `P` via `spectral_theorem`
  let Up : Matrix (Fin d) (Fin d) ℝ := (hP.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let lamP : Fin d → ℝ := hP.1.eigenvalues
  have hlamP : ∀ i, 0 < lamP i := hP.eigenvalues_pos
  have hUp_mul_T : Up * Upᵀ = 1 := by
    simpa [Up, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hP.1.eigenvectorUnitary
  have hUpT_mul : Upᵀ * Up = 1 := by
    simpa [Up, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hP.1.eigenvectorUnitary
  have hP_spec : P = Up * Matrix.diagonal lamP * Upᵀ := by
    simpa [Up, lamP, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hP.1.spectral_theorem
  let Phalf : Matrix (Fin d) (Fin d) ℝ := Up * Matrix.diagonal (fun i => Real.sqrt (lamP i)) * Upᵀ
  let Pinvhalf : Matrix (Fin d) (Fin d) ℝ :=
    Up * Matrix.diagonal (fun i => (Real.sqrt (lamP i))⁻¹) * Upᵀ
  have hPhalf_symm : Phalfᵀ = Phalf := by
    simp only [Phalf, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hPinvhalf_symm : Pinvhalfᵀ = Pinvhalf := by
    simp only [Pinvhalf, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hPhalf_inv : Phalf * Pinvhalf = 1 := by
    have hdiag : Matrix.diagonal (fun i => Real.sqrt (lamP i)) *
        Matrix.diagonal (fun i => (Real.sqrt (lamP i))⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with i
      exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hlamP i))
    calc Phalf * Pinvhalf
        = Up * Matrix.diagonal (fun i => Real.sqrt (lamP i)) * (Upᵀ * Up) *
            Matrix.diagonal (fun i => (Real.sqrt (lamP i))⁻¹) * Upᵀ := by
          simp only [Phalf, Pinvhalf, Matrix.mul_assoc]
      _ = Up * (Matrix.diagonal (fun i => Real.sqrt (lamP i)) *
            Matrix.diagonal (fun i => (Real.sqrt (lamP i))⁻¹)) * Upᵀ := by
          rw [hUpT_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag, Matrix.mul_one, hUp_mul_T]
  have hPinvhalf_inv : Pinvhalf * Phalf = 1 := by
    have hdiag : Matrix.diagonal (fun i => (Real.sqrt (lamP i))⁻¹) *
        Matrix.diagonal (fun i => Real.sqrt (lamP i)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with i
      exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hlamP i))
    calc Pinvhalf * Phalf
        = Up * Matrix.diagonal (fun i => (Real.sqrt (lamP i))⁻¹) * (Upᵀ * Up) *
            Matrix.diagonal (fun i => Real.sqrt (lamP i)) * Upᵀ := by
          simp only [Phalf, Pinvhalf, Matrix.mul_assoc]
      _ = Up * (Matrix.diagonal (fun i => (Real.sqrt (lamP i))⁻¹) *
            Matrix.diagonal (fun i => Real.sqrt (lamP i))) * Upᵀ := by
          rw [hUpT_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag, Matrix.mul_one, hUp_mul_T]
  have hPhalf_sq : Phalf * Phalf = P := by
    have hdiag : Matrix.diagonal (fun i => Real.sqrt (lamP i)) *
        Matrix.diagonal (fun i => Real.sqrt (lamP i)) = Matrix.diagonal lamP := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      exact Real.mul_self_sqrt (le_of_lt (hlamP i))
    calc Phalf * Phalf
        = Up * Matrix.diagonal (fun i => Real.sqrt (lamP i)) * (Upᵀ * Up) *
            Matrix.diagonal (fun i => Real.sqrt (lamP i)) * Upᵀ := by
          simp only [Phalf, Matrix.mul_assoc]
      _ = Up * (Matrix.diagonal (fun i => Real.sqrt (lamP i)) *
            Matrix.diagonal (fun i => Real.sqrt (lamP i))) * Upᵀ := by
          rw [hUpT_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P := by rw [hdiag, ← hP_spec]
  -- Step 2: `S = Phalf * Q * Phalf` is PosDef; diagonalize `S = Us * diagonal μ * Usᵀ`
  let S : Matrix (Fin d) (Fin d) ℝ := Phalf * Q * Phalf
  have hPhalf_inj : Function.Injective Phalf.mulVec := fun x y hxy => by
    have h := congrArg (Pinvhalf *ᵥ ·) hxy
    simpa only [Matrix.mulVec_mulVec, hPinvhalf_inv, Matrix.one_mulVec] using h
  have hS_pd : S.PosDef := by
    simpa [S, Matrix.conjTranspose_eq_transpose_of_trivial, hPhalf_symm] using
      hQ.conjTranspose_mul_mul_same hPhalf_inj
  let Us : Matrix (Fin d) (Fin d) ℝ := (hS_pd.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let mu : Fin d → ℝ := hS_pd.1.eigenvalues
  have hmu : ∀ i, 0 < mu i := hS_pd.eigenvalues_pos
  have hUs_mul_T : Us * Usᵀ = 1 := by
    simpa [Us, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hS_pd.1.eigenvectorUnitary
  have hUsT_mul : Usᵀ * Us = 1 := by
    simpa [Us, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hS_pd.1.eigenvectorUnitary
  have hS_spec : S = Us * Matrix.diagonal mu * Usᵀ := by
    simpa [Us, mu, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hS_pd.1.spectral_theorem
  -- Step 3: Define Hankel singular values `σ i = √(μ i)` and balanced map `M_bal`
  let σ : Fin d → ℝ := fun i => Real.sqrt (mu i)
  have hσ : ∀ i, 0 < σ i := fun i => Real.sqrt_pos.mpr (hmu i)
  let Dhalf : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i => Real.sqrt (σ i))
  let Dinvhalf : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹)
  have hD_inv : Dhalf * Dinvhalf = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hσ i))
  have hDinv_mul : Dinvhalf * Dhalf = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hσ i))
  let M_bal : Matrix (Fin d) (Fin d) ℝ := Dhalf * Usᵀ * Pinvhalf
  let M_bal_inv : Matrix (Fin d) (Fin d) ℝ := Phalf * Us * Dinvhalf
  refine ⟨M_bal, M_bal_inv, σ, hσ, ?_, ?_, ?_, ?_⟩
  · -- M_bal * M_bal_inv = 1
    calc M_bal * M_bal_inv
        = Dhalf * Usᵀ * (Pinvhalf * Phalf) * Us * Dinvhalf := by
          simp only [M_bal, M_bal_inv, Matrix.mul_assoc]
      _ = Dhalf * (Usᵀ * Us) * Dinvhalf := by
          rw [hPinvhalf_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUsT_mul, Matrix.mul_one, hD_inv]
  · -- M_bal_inv * M_bal = 1
    calc M_bal_inv * M_bal
        = Phalf * Us * (Dinvhalf * Dhalf) * Usᵀ * Pinvhalf := by
          simp only [M_bal, M_bal_inv, Matrix.mul_assoc]
      _ = Phalf * (Us * Usᵀ) * Pinvhalf := by
          rw [hDinv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUs_mul_T, Matrix.mul_one, hPhalf_inv]
  · -- M_bal * P * M_balᵀ = diagonal σ
    have hDsq : Dhalf * Dhalf = Matrix.diagonal σ := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      exact Real.mul_self_sqrt (le_of_lt (hσ i))
    have hPinP : Pinvhalf * P * Pinvhalf = 1 := by
      calc Pinvhalf * P * Pinvhalf
          = (Pinvhalf * Phalf) * (Phalf * Pinvhalf) := by
            rw [← hPhalf_sq]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hPinvhalf_inv, hPhalf_inv, Matrix.one_mul]
    calc M_bal * P * M_balᵀ
        = Dhalf * Usᵀ * (Pinvhalf * P * Pinvhalf) * Us * Dhalf := by
          simp only [M_bal, Dhalf, Matrix.transpose_mul, Matrix.transpose_transpose,
            hPinvhalf_symm, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Dhalf * (Usᵀ * Us) * Dhalf := by
          rw [hPinP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal σ := by rw [hUsT_mul, Matrix.mul_one, hDsq]
  · -- M_bal_invᵀ * Q * M_bal_inv = diagonal σ
    have hUsS : Usᵀ * S * Us = Matrix.diagonal mu := by
      calc Usᵀ * S * Us
          = (Usᵀ * Us) * Matrix.diagonal mu * (Usᵀ * Us) := by
            rw [hS_spec]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal mu := by rw [hUsT_mul, Matrix.one_mul, Matrix.mul_one]
    have hDmu : Dinvhalf * Matrix.diagonal mu * Dinvhalf = Matrix.diagonal σ := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      have hsq : Real.sqrt (σ i) * Real.sqrt (σ i) = σ i := Real.mul_self_sqrt (le_of_lt (hσ i))
      have hmusq : σ i * σ i = mu i := Real.mul_self_sqrt (le_of_lt (hmu i))
      have hne : Real.sqrt (σ i) ≠ 0 := Real.sqrt_ne_zero'.mpr (hσ i)
      have hσne : σ i ≠ 0 := ne_of_gt (hσ i)
      field_simp [hne]
      rw [sq, hsq, ← hmusq]
    calc M_bal_invᵀ * Q * M_bal_inv
        = Dinvhalf * (Usᵀ * (Phalf * Q * Phalf) * Us) * Dinvhalf := by
          simp only [M_bal_inv, Dinvhalf, Matrix.transpose_mul, hPhalf_symm,
            Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Dinvhalf * Matrix.diagonal mu * Dinvhalf := by rw [show Phalf * Q * Phalf = S from rfl, hUsS]
      _ = Matrix.diagonal σ := hDmu

/-- Diagonal entry of `R * diagonal σ * Rᵀ` is `∑ k, σ k * (R i k)^2`. -/
lemma diag_mul_diagonal_mul_transpose {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → ℝ)
    (i : Fin d) :
    (R * Matrix.diagonal σ * Rᵀ) i i = ∑ k : Fin d, σ k * (R i k) ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Diagonal entry of `Rinvᵀ * diagonal σ * Rinv` is `∑ k, σ k * (Rinv k i)^2`. -/
lemma diag_transpose_mul_diagonal_mul {d : ℕ} (Rinv : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → ℝ)
    (i : Fin d) :
    (Rinvᵀ * Matrix.diagonal σ * Rinv) i i = ∑ k : Fin d, σ k * (Rinv k i) ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- **HEADLINE THEOREM Q.3a — Universal `GL_d` Global Lower Bound for Per-Row Weight Risk `J_row`:**
For ANY balanced pair `(P, Q)` with Hankel singular values `σ ≥ 0` and ANY invertible
`M ∈ GL_d(ℝ)`, `Tr(M P Mᵀ) * Tr(M⁻¹ᵀ Q M⁻¹) ≥ (∑ k, σ k)^2`, hence
`rowRisk (M P Mᵀ) (M⁻¹ᵀ Q M⁻¹) ≥ (d : ℝ)⁻¹ * (∑ k, σ k)^2`. -/
theorem gl_row_risk_lower_bound {d : ℕ}
    {P Q M_bal M_bal_inv M M_inv : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    (hσ : ∀ k, 0 ≤ σ k)
    (hMb1 : M_bal * M_bal_inv = 1) (hMb2 : M_bal_inv * M_bal = 1)
    (hPbal : M_bal * P * M_balᵀ = Matrix.diagonal σ)
    (hQbal : M_bal_invᵀ * Q * M_bal_inv = Matrix.diagonal σ)
    (hMinv : M_inv * M = 1) :
    (d : ℝ)⁻¹ * (∑ k : Fin d, σ k) ^ 2 ≤
      rowRisk (M * P * Mᵀ) (M_invᵀ * Q * M_inv) := by
  let R : Matrix (Fin d) (Fin d) ℝ := M * M_bal_inv
  let Rinv : Matrix (Fin d) (Fin d) ℝ := M_bal * M_inv
  have hRR : Rinv * R = 1 := by
    calc Rinv * R = M_bal * (M_inv * M) * M_bal_inv := by simp only [R, Rinv, Matrix.mul_assoc]
      _ = 1 := by rw [hMinv, Matrix.mul_one, hMb1]
  have hPt : M * P * Mᵀ = R * Matrix.diagonal σ * Rᵀ := by
    calc M * P * Mᵀ
        = M * (M_bal_inv * M_bal) * P * (M_balᵀ * M_bal_invᵀ) * Mᵀ := by
          rw [hMb2, Matrix.mul_one, ← Matrix.transpose_mul, hMb2, Matrix.transpose_one,
            Matrix.mul_one]
      _ = (M * M_bal_inv) * (M_bal * P * M_balᵀ) * (M * M_bal_inv)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = R * Matrix.diagonal σ * Rᵀ := by rw [hPbal]
  have hQt : M_invᵀ * Q * M_inv = Rinvᵀ * Matrix.diagonal σ * Rinv := by
    calc M_invᵀ * Q * M_inv
        = M_invᵀ * (M_balᵀ * M_bal_invᵀ) * Q * (M_bal_inv * M_bal) * M_inv := by
          rw [hMb2, ← Matrix.transpose_mul, hMb2, Matrix.transpose_one, Matrix.mul_one,
            Matrix.mul_one]
      _ = (M_bal * M_inv)ᵀ * (M_bal_invᵀ * Q * M_bal_inv) * (M_bal * M_inv) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Rinvᵀ * Matrix.diagonal σ * Rinv := by rw [hQbal]
  unfold rowRisk
  rw [hPt, hQt, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg d))
  -- Apply Cauchy-Schwarz on `Fin d × Fin d` to `f(i,k) = √(σ k) * R i k` and `g(i,k) = √(σ k) * Rinv k i`
  have htrP : (R * Matrix.diagonal σ * Rᵀ).trace =
      ∑ p : Fin d × Fin d, (Real.sqrt (σ p.2) * R p.1 p.2) ^ 2 := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, diag_mul_diagonal_mul_transpose]
    refine Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (hσ k)]
  have htrQ : (Rinvᵀ * Matrix.diagonal σ * Rinv).trace =
      ∑ p : Fin d × Fin d, (Real.sqrt (σ p.2) * Rinv p.2 p.1) ^ 2 := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, diag_transpose_mul_diagonal_mul]
    refine Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (hσ k)]
  have hcross : ∑ p : Fin d × Fin d,
      (Real.sqrt (σ p.2) * R p.1 p.2) * (Real.sqrt (σ p.2) * Rinv p.2 p.1) =
      ∑ k : Fin d, σ k := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdiag1 : ∑ i : Fin d, Rinv k i * R i k = 1 := by
      have h := congrFun (congrFun hRR k) k
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    calc ∑ i : Fin d, (Real.sqrt (σ k) * R i k) * (Real.sqrt (σ k) * Rinv k i)
        = ∑ i : Fin d, σ k * (Rinv k i * R i k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsq : Real.sqrt (σ k) * Real.sqrt (σ k) = σ k := Real.mul_self_sqrt (hσ k)
          calc (Real.sqrt (σ k) * R i k) * (Real.sqrt (σ k) * Rinv k i)
              = (Real.sqrt (σ k) * Real.sqrt (σ k)) * (Rinv k i * R i k) := by ring
            _ = σ k * (Rinv k i * R i k) := by rw [hsq]
      _ = σ k * ∑ i : Fin d, Rinv k i * R i k := (Finset.mul_sum ..).symm
      _ = σ k := by rw [hdiag1, mul_one]
  rw [htrP, htrQ, ← hcross]
  exact sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin d × Fin d => Real.sqrt (σ p.2) * R p.1 p.2)
    (fun p : Fin d × Fin d => Real.sqrt (σ p.2) * Rinv p.2 p.1)

/-- **HEADLINE THEOREM Q.3b — Universal `GL_d` Global Lower Bound for Per-Channel Risk `J_chan`:**
For ANY balanced pair `(P, Q)` (`d > 0`) and ANY invertible `M ∈ GL_d(ℝ)`,
`chanRisk (M P Mᵀ) (M⁻¹ᵀ Q M⁻¹) ≥ (d : ℝ)⁻¹ * (∑ k, σ k)^2`. -/
theorem gl_chan_risk_lower_bound {d : ℕ} (hd : 0 < d)
    {P Q M_bal M_bal_inv M M_inv : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    (hσ : ∀ k, 0 ≤ σ k)
    (hMb1 : M_bal * M_bal_inv = 1) (hMb2 : M_bal_inv * M_bal = 1)
    (hPbal : M_bal * P * M_balᵀ = Matrix.diagonal σ)
    (hQbal : M_bal_invᵀ * Q * M_bal_inv = Matrix.diagonal σ)
    (hMinv : M_inv * M = 1) :
    (d : ℝ)⁻¹ * (∑ k : Fin d, σ k) ^ 2 ≤
      chanRisk (M * P * Mᵀ) (M_invᵀ * Q * M_inv) := by
  let R : Matrix (Fin d) (Fin d) ℝ := M * M_bal_inv
  let Rinv : Matrix (Fin d) (Fin d) ℝ := M_bal * M_inv
  have hRR : Rinv * R = 1 := by
    calc Rinv * R = M_bal * (M_inv * M) * M_bal_inv := by simp only [R, Rinv, Matrix.mul_assoc]
      _ = 1 := by rw [hMinv, Matrix.mul_one, hMb1]
  have hPt : M * P * Mᵀ = R * Matrix.diagonal σ * Rᵀ := by
    calc M * P * Mᵀ
        = M * (M_bal_inv * M_bal) * P * (M_balᵀ * M_bal_invᵀ) * Mᵀ := by
          rw [hMb2, Matrix.mul_one, ← Matrix.transpose_mul, hMb2, Matrix.transpose_one,
            Matrix.mul_one]
      _ = (M * M_bal_inv) * (M_bal * P * M_balᵀ) * (M * M_bal_inv)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = R * Matrix.diagonal σ * Rᵀ := by rw [hPbal]
  have hQt : M_invᵀ * Q * M_inv = Rinvᵀ * Matrix.diagonal σ * Rinv := by
    calc M_invᵀ * Q * M_inv
        = M_invᵀ * (M_balᵀ * M_bal_invᵀ) * Q * (M_bal_inv * M_bal) * M_inv := by
          rw [hMb2, ← Matrix.transpose_mul, hMb2, Matrix.transpose_one, Matrix.mul_one,
            Matrix.mul_one]
      _ = (M_bal * M_inv)ᵀ * (M_bal_invᵀ * Q * M_bal_inv) * (M_bal * M_inv) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Rinvᵀ * Matrix.diagonal σ * Rinv := by rw [hQbal]
  -- Step 1: Per-channel Cauchy-Schwarz: ∑ k, σ k * Rinv k i * R i k ≤ √(P̃_ii) * √(Q̃_ii)
  have hper : ∀ i : Fin d,
      ∑ k : Fin d, σ k * (Rinv k i * R i k) ≤
        Real.sqrt ((R * Matrix.diagonal σ * Rᵀ) i i) *
          Real.sqrt ((Rinvᵀ * Matrix.diagonal σ * Rinv) i i) := by
    intro i
    have hPeq : (R * Matrix.diagonal σ * Rᵀ) i i =
        ∑ k : Fin d, (Real.sqrt (σ k) * R i k) ^ 2 := by
      rw [diag_mul_diagonal_mul_transpose]
      refine Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (hσ k)]
    have hQeq : (Rinvᵀ * Matrix.diagonal σ * Rinv) i i =
        ∑ k : Fin d, (Real.sqrt (σ k) * Rinv k i) ^ 2 := by
      rw [diag_transpose_mul_diagonal_mul]
      refine Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (hσ k)]
    have hceq : ∑ k : Fin d, σ k * (Rinv k i * R i k) =
        ∑ k : Fin d, (Real.sqrt (σ k) * R i k) * (Real.sqrt (σ k) * Rinv k i) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsq : Real.sqrt (σ k) * Real.sqrt (σ k) = σ k := Real.mul_self_sqrt (hσ k)
      calc σ k * (Rinv k i * R i k)
          = (Real.sqrt (σ k) * Real.sqrt (σ k)) * (Rinv k i * R i k) := by rw [hsq]
        _ = (Real.sqrt (σ k) * R i k) * (Real.sqrt (σ k) * Rinv k i) := by ring
    rw [hPeq, hQeq, hceq]
    exact sum_le_sqrt_mul_sqrt Finset.univ
      (fun k => Real.sqrt (σ k) * R i k) (fun k => Real.sqrt (σ k) * Rinv k i)
  -- Step 2: Sum over `i` to get `∑ k, σ k ≤ ∑ i, √(P̃_ii) * √(Q̃_ii)`
  have hsum_le : ∑ k : Fin d, σ k ≤
      ∑ i : Fin d, Real.sqrt ((R * Matrix.diagonal σ * Rᵀ) i i) *
        Real.sqrt ((Rinvᵀ * Matrix.diagonal σ * Rinv) i i) := by
    calc ∑ k : Fin d, σ k
        = ∑ k : Fin d, σ k * ∑ i : Fin d, Rinv k i * R i k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have h := congrFun (congrFun hRR k) k
          have h1 : ∑ i : Fin d, Rinv k i * R i k = 1 := by
            simpa [Matrix.mul_apply, Matrix.one_apply] using h
          rw [h1, mul_one]
      _ = ∑ k : Fin d, ∑ i : Fin d, σ k * (Rinv k i * R i k) :=
          Finset.sum_congr rfl fun k _ => Finset.mul_sum ..
      _ = ∑ i : Fin d, ∑ k : Fin d, σ k * (Rinv k i * R i k) := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun i _ => hper i
  -- Step 3: Outer Cauchy-Schwarz on `i` against constant `1`: `(∑ a_i)^2 ≤ d * ∑ a_i^2`
  have houter := sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1 : ℝ))
    (fun i => Real.sqrt ((R * Matrix.diagonal σ * Rᵀ) i i) *
      Real.sqrt ((Rinvᵀ * Matrix.diagonal σ * Rinv) i i))
  have hPnn : ∀ i, 0 ≤ (R * Matrix.diagonal σ * Rᵀ) i i := fun i => by
    rw [diag_mul_diagonal_mul_transpose]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hσ k) (sq_nonneg _)
  have hQnn : ∀ i, 0 ≤ (Rinvᵀ * Matrix.diagonal σ * Rinv) i i := fun i => by
    rw [diag_transpose_mul_diagonal_mul]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hσ k) (sq_nonneg _)
  have hsq_le : (∑ k : Fin d, σ k) ^ 2 ≤
      (d : ℝ) * chanRisk (R * Matrix.diagonal σ * Rᵀ) (Rinvᵀ * Matrix.diagonal σ * Rinv) := by
    have hσ_sum_nn : 0 ≤ ∑ k : Fin d, σ k := Finset.sum_nonneg fun k _ => hσ k
    have hstep1 : (∑ k : Fin d, σ k) ^ 2 ≤
        (∑ i : Fin d, Real.sqrt ((R * Matrix.diagonal σ * Rᵀ) i i) *
          Real.sqrt ((Rinvᵀ * Matrix.diagonal σ * Rinv) i i)) ^ 2 :=
      pow_le_pow_left₀ hσ_sum_nn hsum_le 2
    have hstep2 : (∑ i : Fin d, 1 * (Real.sqrt ((R * Matrix.diagonal σ * Rᵀ) i i) *
          Real.sqrt ((Rinvᵀ * Matrix.diagonal σ * Rinv) i i))) ^ 2 ≤
        (d : ℝ) * chanRisk (R * Matrix.diagonal σ * Rᵀ) (Rinvᵀ * Matrix.diagonal σ * Rinv) := by
      refine houter.trans_eq ?_
      have hcard : (∑ _i : Fin d, (1 : ℝ) ^ 2) = (d : ℝ) := by simp
      rw [hcard]
      congr 1
      unfold chanRisk
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hPnn i), Real.sq_sqrt (hQnn i)]
    simp only [one_mul] at hstep2
    exact hstep1.trans hstep2
  rw [hPt, hQt]
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [inv_mul_le_iff₀ hdpos]
  exact hsq_le

/-- **HEADLINE THEOREM Q.3c — Simultaneous Exact Achievement by Balanced-Hadamard `M* = H * M_bal`:**
For ANY flat orthogonal matrix `H` (e.g. Walsh–Hadamard), setting `M* = H * M_bal` and
`M*_inv = M_bal_inv * Hᵀ` achieves BOTH `J_chan(M*) = (1/d)(∑ σ_k)^2` and
`J_row(M*) = (1/d)(∑ σ_k)^2` identically (exact global optimum over all of `GL_d(ℝ)`). -/
theorem gl_balanced_hadamard_achieves_opt {d : ℕ} (hd : 0 < d)
    {P Q M_bal M_bal_inv H : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    (hPbal : M_bal * P * M_balᵀ = Matrix.diagonal σ)
    (hQbal : M_bal_invᵀ * Q * M_bal_inv = Matrix.diagonal σ)
    (hH : IsFlatOrthogonal H) :
    let M_star := H * M_bal
    let M_star_inv := M_bal_inv * Hᵀ
    (∀ i, (M_star * P * M_starᵀ) i i = (d : ℝ)⁻¹ * ∑ k : Fin d, σ k) ∧
    (∀ i, (M_star_invᵀ * Q * M_star_inv) i i = (d : ℝ)⁻¹ * ∑ k : Fin d, σ k) ∧
    chanRisk (M_star * P * M_starᵀ) (M_star_invᵀ * Q * M_star_inv) =
      (d : ℝ)⁻¹ * (∑ k : Fin d, σ k) ^ 2 ∧
    rowRisk (M_star * P * M_starᵀ) (M_star_invᵀ * Q * M_star_inv) =
      (d : ℝ)⁻¹ * (∑ k : Fin d, σ k) ^ 2 := by
  intro M_star M_star_inv
  have hPt : M_star * P * M_starᵀ = H * Matrix.diagonal σ * Hᵀ := by
    calc (H * M_bal) * P * (H * M_bal)ᵀ
        = H * (M_bal * P * M_balᵀ) * Hᵀ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = H * Matrix.diagonal σ * Hᵀ := by rw [hPbal]
  have hQt : M_star_invᵀ * Q * M_star_inv = H * Matrix.diagonal σ * Hᵀ := by
    calc (M_bal_inv * Hᵀ)ᵀ * Q * (M_bal_inv * Hᵀ)
        = H * (M_bal_invᵀ * Q * M_bal_inv) * Hᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
      _ = H * Matrix.diagonal σ * Hᵀ := by rw [hQbal]
  have hdiag : ∀ i : Fin d, (H * Matrix.diagonal σ * Hᵀ) i i = (d : ℝ)⁻¹ * ∑ k : Fin d, σ k := by
    intro i
    rw [diag_mul_diagonal_mul_transpose, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [hH.2.2 i k, mul_comm]
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have htr : (H * Matrix.diagonal σ * Hᵀ).trace = ∑ k : Fin d, σ k := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hdne, one_mul]
  refine ⟨fun i => by rw [hPt, hdiag], fun i => by rw [hQt, hdiag], ?_, ?_⟩
  · unfold chanRisk
    simp only [hPt, hQt, hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hdne]
  · unfold rowRisk
    rw [hPt, hQt, htr]
    ring

/-- **Strict Invariance of Positive Diagonal Scaling (`Diag_+(d)` — AWQ / SmoothQuant):**
Diagonal rescaling `D = diagonal α` (`α i ≠ 0`) leaves every channel product `(D P D)ᵢᵢ (D⁻¹ Q D⁻¹)ᵢᵢ`
and hence `chanRisk` identically unchanged. -/
theorem diag_scaling_leaves_chan_risk_invariant {d : ℕ}
    (P Q : Matrix (Fin d) (Fin d) ℝ) (α : Fin d → ℝ) (hα : ∀ i, α i ≠ 0) :
    chanRisk (Matrix.diagonal α * P * Matrix.diagonal α)
      (Matrix.diagonal (fun i => (α i)⁻¹) * Q * Matrix.diagonal (fun i => (α i)⁻¹)) =
      chanRisk P Q := by
  unfold chanRisk
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h := hα i
  field_simp [h]

/-- **Orthogonal Hadamard (`O(d)`, QuaRot/QuIP#) Formula & Unbounded Strict Separation:**
(1) Any orthogonal `H` gives `rowRisk (H P Hᵀ) (H Q Hᵀ) = (1/d) * Tr(P) * Tr(Q)`.
(2) On the 2×2 outlier-in-low-Fisher family `P = diag(a, 1), Q = diag(a⁻¹, 1)` (`a > 1`),
Balanced-Hadamard achieves `J = 2` while Orthogonal Hadamard suffers `(a + 1)(a⁻¹ + 1)/2 > 2`,
strictly worse by `(a - 1)^2 / (2a) → ∞` as `a → ∞`! -/
theorem orth_hadamard_row_risk {d : ℕ} (P Q H : Matrix (Fin d) (Fin d) ℝ)
    (hHT : Hᵀ * H = 1) :
    rowRisk (H * P * Hᵀ) (H * Q * Hᵀ) = (d : ℝ)⁻¹ * P.trace * Q.trace := by
  unfold rowRisk
  have h1 : (H * P * Hᵀ).trace = P.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hHT, Matrix.one_mul]
  have h2 : (H * Q * Hᵀ).trace = Q.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hHT, Matrix.one_mul]
  rw [h1, h2]

theorem orth_vs_balanced_strict_gap_2x2 (a : ℝ) (ha : 1 < a) :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a⁻¹, 1]
    let σ : Fin 2 → ℝ := ![1, 1]
    (2 : ℝ)⁻¹ * (∑ k : Fin 2, σ k) ^ 2 < (2 : ℝ)⁻¹ * P.trace * Q.trace ∧
    (2 : ℝ)⁻¹ * P.trace * Q.trace - (2 : ℝ)⁻¹ * (∑ k : Fin 2, σ k) ^ 2 =
      (a - 1) ^ 2 / (2 * a) := by
  intro P Q σ
  have ha0 : a ≠ 0 := ne_of_gt (lt_trans zero_lt_one ha)
  have htrP : P.trace = a + 1 := by simp [P, Matrix.trace, Fin.sum_univ_two]
  have htrQ : Q.trace = a⁻¹ + 1 := by simp [Q, Matrix.trace, Fin.sum_univ_two]
  have hsum : (∑ k : Fin 2, σ k) = 2 := by simp [σ, Fin.sum_univ_two]; norm_num
  have hdiff : (2 : ℝ)⁻¹ * P.trace * Q.trace - (2 : ℝ)⁻¹ * (∑ k : Fin 2, σ k) ^ 2 =
      (a - 1) ^ 2 / (2 * a) := by
    rw [htrP, htrQ, hsum]
    field_simp [ha0]
    ring
  refine ⟨?_, hdiff⟩
  have hpos : 0 < (a - 1) ^ 2 / (2 * a) := by
    apply div_pos (sq_pos_of_pos (sub_pos.mpr ha))
    linarith
  linarith

end GLBalancedHadamard

/-! ### Section 3 — Theorem Q.3b: Exact Post-Training Hankel Latent Truncation MSE -/

section HankelTruncation

/-- Coordinate projection `Π_S` onto a retained mode subset `S ⊆ Fin d`. -/
def projDiag {d : ℕ} (S : Finset (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun j => if j ∈ S then (1 : ℝ) else 0

/-- **HEADLINE THEOREM Q.3b — Exact Post-Training Hankel Latent Truncation MSE:**
In the balanced gauge `(M_bal P M_balᵀ = diag σ, M_bal⁻¹ᵀ Q M_bal⁻¹ = diag σ)`, projecting
values onto retained modes `S` via `T = M_bal⁻¹ * Π_S * M_bal` has exact downstream Fisher MSE
`Tr(Q (I - T) P (I - T)ᵀ) = ∑ j ∉ S, (σ j) ^ 2`. -/
theorem hankel_truncation_exact_mse {d : ℕ}
    {P Q M_bal M_bal_inv : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    (hMb2 : M_bal_inv * M_bal = 1)
    (hPbal : M_bal * P * M_balᵀ = Matrix.diagonal σ)
    (hQbal : M_bal_invᵀ * Q * M_bal_inv = Matrix.diagonal σ)
    (S : Finset (Fin d)) :
    let E_op := (1 : Matrix (Fin d) (Fin d) ℝ) - M_bal_inv * projDiag S * M_bal
    (Q * E_op * P * E_opᵀ).trace = ∑ j ∈ Finset.univ \ S, (σ j) ^ 2 := by
  intro E_op
  let Pc : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun j => if j ∈ S then (0 : ℝ) else 1
  have hE : E_op = M_bal_inv * Pc * M_bal := by
    have hsum : (1 : Matrix (Fin d) (Fin d) ℝ) - projDiag S = Pc := by
      ext i j
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ S <;> simp [projDiag, Pc, hi]
      · simp [projDiag, Pc, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
    calc E_op = M_bal_inv * (1 : Matrix (Fin d) (Fin d) ℝ) * M_bal -
            M_bal_inv * projDiag S * M_bal := by
          simp only [E_op, Matrix.mul_one, hMb2]
      _ = M_bal_inv * ((1 : Matrix (Fin d) (Fin d) ℝ) - projDiag S) * M_bal := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = M_bal_inv * Pc * M_bal := by rw [hsum]
  have hPcT : Pcᵀ = Pc := Matrix.diagonal_transpose _
  have hcyc : (Q * E_op * P * E_opᵀ).trace =
      (Matrix.diagonal σ * Pc * Matrix.diagonal σ * Pc).trace := by
    rw [hE, Matrix.transpose_mul, Matrix.transpose_mul, hPcT]
    calc (Q * (M_bal_inv * Pc * M_bal) * P * (M_balᵀ * (Pc * M_bal_invᵀ))).trace
        = ((Q * M_bal_inv * Pc * M_bal * P * M_balᵀ * Pc) * M_bal_invᵀ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (M_bal_invᵀ * (Q * M_bal_inv * Pc * M_bal * P * M_balᵀ * Pc)).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((M_bal_invᵀ * Q * M_bal_inv) * Pc * (M_bal * P * M_balᵀ) * Pc).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal σ * Pc * Matrix.diagonal σ * Pc).trace := by rw [hPbal, hQbal]
  rw [hcyc]
  have hprod : Matrix.diagonal σ * Pc * Matrix.diagonal σ * Pc =
      Matrix.diagonal (fun j => if j ∈ S then (0 : ℝ) else (σ j) ^ 2) := by
    simp only [Pc, Matrix.diagonal_mul_diagonal]
    congr 1; ext j
    by_cases hj : j ∈ S <;> simp [hj, sq]
  rw [hprod, Matrix.trace_diagonal]
  have hite : (∑ j : Fin d, if j ∈ S then (0 : ℝ) else (σ j) ^ 2) =
      ∑ j : Fin d, if j ∉ S then (σ j) ^ 2 else 0 :=
    Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ S <;> simp [hj]
  rw [hite, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j; simp

end HankelTruncation

/-! ### Section 4 — Theorems Q.3c & Q.7: GQA V–O `GL_{dv}` & GatedDeltaNet `GL_{dv} × O(dk)` Invariance -/

section ArchitectureSymmetries

/-- **Theorem Q.3c — Exact Zero-FLOP `GL_{dv}` Gauge Invariance of `G`-Head GQA Attention V–O:**
Unobstructed by RoPE, QK-Norm, GQA group ratio `G`, and arbitrary softmax weights `π_{g,i}`. -/
theorem gqa_vo_gl_invariance {G L dv d_in d_out : ℕ}
    (π : Fin G → Fin L → ℝ)
    (W_O : Fin G → Matrix (Fin d_out) (Fin dv) ℝ)
    (W_V : Matrix (Fin dv) (Fin d_in) ℝ)
    (x : Fin L → Fin d_in → ℝ)
    (M M_inv : Matrix (Fin dv) (Fin dv) ℝ) (hM : M_inv * M = 1) :
    ∑ g : Fin G, (W_O g * M_inv) *ᵥ (∑ i : Fin L, π g i • ((M * W_V) *ᵥ x i)) =
      ∑ g : Fin G, W_O g *ᵥ (∑ i : Fin L, π g i • (W_V *ᵥ x i)) := by
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
  congr 1
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc M_inv M W_V,
    hM, Matrix.one_mul]

/-- Outer product `u vᵀ` of two real vectors. -/
def vecOuter {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => u i * v j

lemma vecOuter_mul_left_right {dv dk : ℕ}
    (M : Matrix (Fin dv) (Fin dv) ℝ) (U : Matrix (Fin dk) (Fin dk) ℝ)
    (v : Fin dv → ℝ) (k : Fin dk → ℝ) :
    vecOuter (M *ᵥ v) (U *ᵥ k) = M * vecOuter v k * Uᵀ := by
  ext i j
  simp only [vecOuter, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  calc (∑ a : Fin dv, M i a * v a) * (∑ b : Fin dk, U j b * k b)
      = ∑ b : Fin dk, (∑ a : Fin dv, M i a * (v a * k b)) * U j b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring

/-- One step of the GatedDeltaNet linear-attention recurrence:
`S_{t+1} = α_t • S_t * (I - β_t • k_t k_tᵀ) + β_t • (v_t k_tᵀ)`. -/
def deltaNetStep {dv dk : ℕ} (α β : ℝ) (k : Fin dk → ℝ) (v : Fin dv → ℝ)
    (S : Matrix (Fin dv) (Fin dk) ℝ) : Matrix (Fin dv) (Fin dk) ℝ :=
  α • (S * (1 - β • vecOuter k k)) + β • vecOuter v k

/-- Multi-step GatedDeltaNet trajectory starting from `S_0 = 0`. -/
def deltaNetState {dv dk : ℕ} (α β : ℕ → ℝ) (k : ℕ → Fin dk → ℝ) (v : ℕ → Fin dv → ℝ) :
    ℕ → Matrix (Fin dv) (Fin dk) ℝ
  | 0 => 0
  | t + 1 => deltaNetStep (α t) (β t) (k t) (v t) (deltaNetState α β k v t)

/-- **One-Step `GL_{dv} × O(dk)` Equivariance of GatedDeltaNet:** -/
theorem deltanet_step_gl_ortho_equivariance {dv dk : ℕ}
    (M : Matrix (Fin dv) (Fin dv) ℝ) (U : Matrix (Fin dk) (Fin dk) ℝ)
    (hU : Uᵀ * U = 1) (α β : ℝ) (k : Fin dk → ℝ) (v : Fin dv → ℝ)
    (S : Matrix (Fin dv) (Fin dk) ℝ) :
    deltaNetStep α β (U *ᵥ k) (M *ᵥ v) (M * S * Uᵀ) = M * deltaNetStep α β k v S * Uᵀ := by
  unfold deltaNetStep
  have hkk : vecOuter (U *ᵥ k) (U *ᵥ k) = U * vecOuter k k * Uᵀ := vecOuter_mul_left_right U U k k
  have hvk : vecOuter (M *ᵥ v) (U *ᵥ k) = M * vecOuter v k * Uᵀ := vecOuter_mul_left_right M U v k
  rw [hkk, hvk]
  have h1 : (M * S * Uᵀ) * (1 - β • (U * vecOuter k k * Uᵀ)) =
      M * (S * (1 - β • vecOuter k k)) * Uᵀ := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_one, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    congr 1
    calc M * S * Uᵀ * (U * vecOuter k k * Uᵀ)
        = M * S * (Uᵀ * U) * vecOuter k k * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = M * (S * vecOuter k k) * Uᵀ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul]

/-- **HEADLINE THEOREM Q.7a — Exact Multi-Step `GL_{dv} × O(dk)` Trajectory Equivariance:**
For every horizon `t : ℕ`, every `M ∈ GL_{dv}(ℝ)`, and every `U ∈ O(dk)`,
`S̃_t = M * S_t * Uᵀ`. -/
theorem deltanet_trajectory_gl_ortho_equivariance {dv dk : ℕ}
    (M : Matrix (Fin dv) (Fin dv) ℝ) (U : Matrix (Fin dk) (Fin dk) ℝ)
    (hU : Uᵀ * U = 1) (α β : ℕ → ℝ) (k : ℕ → Fin dk → ℝ) (v : ℕ → Fin dv → ℝ) :
    ∀ t : ℕ, deltaNetState α β (fun s => U *ᵥ k s) (fun s => M *ᵥ v s) t =
      M * deltaNetState α β k v t * Uᵀ
  | 0 => by simp [deltaNetState]
  | t + 1 => by
    simp only [deltaNetState]
    rw [deltanet_trajectory_gl_ortho_equivariance M U hU α β k v t]
    exact deltanet_step_gl_ortho_equivariance M U hU (α t) (β t) (k t) (v t) _

/-- **HEADLINE THEOREM Q.7b — Exact Zero-FLOP `GL_{dv} × O(dk)` Output Invariance of GatedDeltaNet:**
Transforming `(W_O, v_s, k_s, q_t) ↦ (W_O M⁻¹, M v_s, U k_s, U q_t)` leaves every output
`y_t = W_O (S_t q_t)` 100% identically invariant at every step `t : ℕ`! -/
theorem deltanet_trajectory_gl_ortho_invariance {dv dk d_out : ℕ}
    (W_O : Matrix (Fin d_out) (Fin dv) ℝ)
    (M M_inv : Matrix (Fin dv) (Fin dv) ℝ) (U : Matrix (Fin dk) (Fin dk) ℝ)
    (hM : M_inv * M = 1) (hU : Uᵀ * U = 1)
    (α β : ℕ → ℝ) (k q : ℕ → Fin dk → ℝ) (v : ℕ → Fin dv → ℝ) (t : ℕ) :
    (W_O * M_inv) *ᵥ
        (deltaNetState α β (fun s => U *ᵥ k s) (fun s => M *ᵥ v s) t *ᵥ (U *ᵥ q t)) =
      W_O *ᵥ (deltaNetState α β k v t *ᵥ q t) := by
  rw [deltanet_trajectory_gl_ortho_equivariance M U hU α β k v t]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  calc W_O * M_inv * (M * deltaNetState α β k v t * Uᵀ) * U
      = W_O * (M_inv * M) * deltaNetState α β k v t * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
    _ = W_O * deltaNetState α β k v t := by rw [hM, hU, Matrix.mul_one, Matrix.mul_one]

/-- **HEADLINE THEOREM Q.7c — Exact Closed-Form Horizon Sensitivity Identity:**
For every `T ≥ 1` and every `ρ : ℝ`, the exact first-order decay-bias sum obeys
`(1 - ρ)^2 * ∑ k ∈ Finset.range T, (k : ℝ) * ρ^k = ρ * (1 - T * ρ^(T - 1) + (T - 1) * ρ^T)`. -/
theorem deltanet_horizon_sensitivity_exact (ρ : ℝ) :
    ∀ T : ℕ, 1 ≤ T →
      (1 - ρ) ^ 2 * ∑ k ∈ Finset.range T, (k : ℝ) * ρ ^ k =
        ρ * (1 - (T : ℝ) * ρ ^ (T - 1) + ((T - 1 : ℕ) : ℝ) * ρ ^ T)
  | 0, h => by omega
  | 1, _ => by simp
  | T + 2, _ => by
    have ih := deltanet_horizon_sensitivity_exact ρ (T + 1) (by omega)
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : T + 1 - 1 = T := by omega
    have h2 : T + 2 - 1 = T + 1 := by omega
    rw [h1, h2]
    push_cast
    ring

end ArchitectureSymmetries

/-! ### Section 5 — Theorem Q.5b: Hierarchical Empirical-Bayes GQA Nullspace Preservation -/

section HierarchicalEBGQA

/-- **Theorem Q.5b — Exact Nullspace Preservation of Hierarchical EB Per-Query-Head `β^(g)`:**
Any head-specific dual-ridge update `B_eb = B_shared + M_gᵀ *ᵥ z` anchored around the pooled
GQA group estimate `B_shared` preserves `u ⬝ᵥ B_eb = u ⬝ᵥ B_shared` identically on every
unobserved query direction `u ∈ ker(M_g)`. -/
theorem hierarchical_eb_nullspace_preservation {n_g t : ℕ}
    (M_g : Matrix (Fin n_g) (Fin t) ℝ) (B_shared u : Fin t → ℝ) (z : Fin n_g → ℝ)
    (hu : M_g *ᵥ u = 0) :
    u ⬝ᵥ (B_shared + M_gᵀ *ᵥ z) = u ⬝ᵥ B_shared := by
  rw [dotProduct_add]
  have h0 : u ⬝ᵥ (M_gᵀ *ᵥ z) = 0 := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm, hu, dotProduct_zero]
  rw [h0, add_zero]

end HierarchicalEBGQA

#print axioms kronecker_gptq_2d_exact_loss
#print axioms exists_balanced_realization
#print axioms gl_row_risk_lower_bound
#print axioms gl_chan_risk_lower_bound
#print axioms gl_balanced_hadamard_achieves_opt
#print axioms diag_scaling_leaves_chan_risk_invariant
#print axioms orth_vs_balanced_strict_gap_2x2
#print axioms hankel_truncation_exact_mse
#print axioms gqa_vo_gl_invariance
#print axioms deltanet_trajectory_gl_ortho_invariance
#print axioms deltanet_horizon_sensitivity_exact
#print axioms hierarchical_eb_nullspace_preservation

end Gnomon.OperatorQuant
