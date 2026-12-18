/-
Copyright (c) 2026 LocalSymmetry / Gnomon Project. All rights reserved.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Companion Exact Theorems: Allocation Inversion (`Q.2b`), RoPE Centralizer (`Q.3d`), & Radial-Block SwiGLU (`Law A3`)
-/

namespace Gnomon.OperatorQuant

open scoped BigOperators Matrix

/-! ### Theorem Q.2b — Compensation-Shadow Allocation Inversion (2×2 Exact Witness) -/

/-- Correlated 2×2 input Hessian `H_A = [[1, c], [c, 1]]` (`|c| < 1`), with marginal diagonal
`H_A 0 0 = H_A 1 1 = 1` and trace `2` identical to isotropic `H_B = I_2`. -/
def corrHess2 (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, c; c, 1]

/-- Exact upper-triangular inverse Cholesky factor `U_A` of `corrHess2 c` (`0 < 1 - c^2`):
`U_A = [[(1 - c^2)^(-1/2), -c (1 - c^2)^(-1/2)], [0, 1]]`. -/
noncomputable def invCholCorr2 (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let s := Real.sqrt (1 - c ^ 2)
  !![s⁻¹, -c * s⁻¹; 0, 1]

/-- Exact factorization `U_A * H_A * U_Aᵀ = 1` and upper-triangularity for `|c| < 1`. -/
theorem invCholCorr2_exact {c : ℝ} (hc : c ^ 2 < 1) :
    invCholCorr2 c * corrHess2 c * (invCholCorr2 c)ᵀ = 1 ∧
    invCholCorr2 c 1 0 = 0 ∧
    (invCholCorr2 c 0 0)⁻¹ ^ 2 + (invCholCorr2 c 1 1)⁻¹ ^ 2 = 2 - c ^ 2 := by
  have hpos : 0 < 1 - c ^ 2 := sub_pos.mpr hc
  have hsne : Real.sqrt (1 - c ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hsq : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  refine ⟨?_, by simp [invCholCorr2], ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [invCholCorr2, corrHess2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    · field_simp [hsne]; rw [hsq]; ring
    · field_simp [hsne]; ring
  · simp only [invCholCorr2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      inv_inv, inv_one, one_pow]
    rw [hsq]; ring

/-- **HEADLINE THEOREM Q.2b — Compensation-Shadow Allocation Inversion:**
Two equal-size layers with IDENTICAL marginal diagonals (`H_A i i = H_B i i = 1`) and IDENTICAL
traces (`Tr(H_A) = Tr(H_B) = 2`) receive IDENTICAL RTN-Fisher / `imatrix` / trace priority, yet
for ANY `c ≠ 0` (`c^2 < 1`) and ANY lower-vs-higher bit noise `0 ≤ δ3_sq < δ2_sq`, allocating
the extra bit to isotropic Layer B beats allocating it to correlated Layer A under compensated
GPTQ by the exact strict gap `c^2 * (δ2_sq - δ3_sq) > 0`. -/
theorem compensation_shadow_allocation_inversion_2x2 {c δ2_sq δ3_sq : ℝ}
    (hc0 : c ≠ 0) (hc1 : c ^ 2 < 1) (hδ : δ3_sq < δ2_sq) :
    let H_A := corrHess2 c
    let H_B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S_A := (invCholCorr2 c 0 0)⁻¹ ^ 2 + (invCholCorr2 c 1 1)⁻¹ ^ 2
    let S_B := ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0)⁻¹ ^ 2 +
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1)⁻¹ ^ 2
    (∀ i, H_A i i = H_B i i) ∧
    H_A.trace = H_B.trace ∧
    S_A * δ2_sq + S_B * δ3_sq < S_A * δ3_sq + S_B * δ2_sq ∧
    (S_A * δ3_sq + S_B * δ2_sq) - (S_A * δ2_sq + S_B * δ3_sq) = c ^ 2 * (δ2_sq - δ3_sq) := by
  intro H_A H_B S_A S_B
  have hSA : S_A = 2 - c ^ 2 := (invCholCorr2_exact hc1).2.2
  have hSB : S_B = 2 := by
    simp only [S_B, Matrix.one_apply_eq, inv_one, one_pow]; norm_num
  have hdiag : ∀ i : Fin 2, H_A i i = H_B i i := by
    intro i; fin_cases i <;> simp [H_A, H_B, corrHess2]
  have htr : H_A.trace = H_B.trace := by
    simp [H_A, H_B, corrHess2, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hgap : (S_A * δ3_sq + S_B * δ2_sq) - (S_A * δ2_sq + S_B * δ3_sq) =
      c ^ 2 * (δ2_sq - δ3_sq) := by
    rw [hSA, hSB]; ring
  have hpos : 0 < c ^ 2 * (δ2_sq - δ3_sq) := mul_pos (sq_pos_of_ne_zero hc0) (sub_pos.mpr hδ)
  exact ⟨hdiag, htr, by linarith, hgap⟩

/-! ### Theorem Q.3d — Exact 2D Conformal RoPE Centralizer `(ℂ×)` Invariance -/

/-- 2×2 planar rotation matrix `R(c, s) = [[c, -s], [s, c]]`. -/
def rot2 (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c, -s; s, c]

/-- 2×2 conformal scaling-rotation `G(r, c, s) = r • R(c, s) ∈ ℝ_{>0} · SO(2)`. -/
def conf2 (r c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  r • rot2 c s

lemma conf2_comm_rot2 (r c s c' s' : ℝ) :
    conf2 r c s * rot2 c' s' = rot2 c' s' * conf2 r c s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conf2, rot2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **HEADLINE THEOREM Q.3d — Exact 2D Conformal RoPE Gauge Invariance (`(ℂ×)^{dk/2}`):**
For ANY scaling `r ≠ 0`, ANY unit phase `(c, s)` (`c^2 + s^2 = 1`), and ANY RoPE rotations
`R(c1, s1)` and `R(c2, s2)`, transforming `(q, k) ↦ (G(r⁻¹, c, s) q, G(r, c, s) k)` leaves
the RoPE attention logit `(R(θ₁) q) ⬝ᵥ (R(θ₂) k)` 100% identically invariant. -/
theorem rope_2d_conformal_dotProduct_invariance {r c s c1 s1 c2 s2 : ℝ}
    (hr : r ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1) (q k : Fin 2 → ℝ) :
    (rot2 c1 s1 *ᵥ (conf2 r⁻¹ c s *ᵥ q)) ⬝ᵥ (rot2 c2 s2 *ᵥ (conf2 r c s *ᵥ k)) =
      (rot2 c1 s1 *ᵥ q) ⬝ᵥ (rot2 c2 s2 *ᵥ k) := by
  have hT : (conf2 r⁻¹ c s)ᵀ * conf2 r c s = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [conf2, rot2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    · calc r⁻¹ * c * (r * c) + r⁻¹ * s * (r * s) = (r⁻¹ * r) * (c ^ 2 + s ^ 2) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hr, hcs, mul_one]
    · ring
    · ring
    · calc r⁻¹ * s * (r * s) + r⁻¹ * c * (r * c) = (r⁻¹ * r) * (c ^ 2 + s ^ 2) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hr, hcs, mul_one]
  have h1 : rot2 c1 s1 *ᵥ (conf2 r⁻¹ c s *ᵥ q) = conf2 r⁻¹ c s *ᵥ (rot2 c1 s1 *ᵥ q) := by
    rw [Matrix.mulVec_mulVec, ← conf2_comm_rot2, ← Matrix.mulVec_mulVec]
  have h2 : rot2 c2 s2 *ᵥ (conf2 r c s *ᵥ k) = conf2 r c s *ᵥ (rot2 c2 s2 *ᵥ k) := by
    rw [Matrix.mulVec_mulVec, ← conf2_comm_rot2, ← Matrix.mulVec_mulVec]
  rw [h1, h2, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, hT, Matrix.one_mulVec, dotProduct_comm]

/-! ### Architectural Design Law A3 — Exact `O(k) × GL_k(ℝ)` Symmetry of Radial-Block SwiGLU -/

/-- **HEADLINE THEOREM (Design Law A3) — Exact `O(k) × GL_k(ℝ)` Symmetry of Radial-Block SwiGLU:**
Replacing coordinate-wise SwiGLU by a radial block gate `φ(‖W_gate x‖₂²) • (W_up x)` on each
`k`-dimensional block makes the MLP block 100% invariant under EVERY orthogonal `O ∈ O(k)` on
`W_gate` AND EVERY invertible `M ∈ GL_k(ℝ)` on `(W_up, W_down)` at zero extra inference FLOPs. -/
theorem radial_block_swiglu_gl_ortho_invariance {k d_in d_out : ℕ}
    (φ : ℝ → ℝ)
    (W_gate W_up : Matrix (Fin k) (Fin d_in) ℝ)
    (W_down : Matrix (Fin d_out) (Fin k) ℝ)
    (O M M_inv : Matrix (Fin k) (Fin k) ℝ)
    (hO : Oᵀ * O = 1) (hM : M_inv * M = 1) (x : Fin d_in → ℝ) :
    (W_down * M_inv) *ᵥ
        (φ (((O * W_gate) *ᵥ x) ⬝ᵥ ((O * W_gate) *ᵥ x)) • ((M * W_up) *ᵥ x)) =
      W_down *ᵥ (φ ((W_gate *ᵥ x) ⬝ᵥ (W_gate *ᵥ x)) • (W_up *ᵥ x)) := by
  have hnorm : ((O * W_gate) *ᵥ x) ⬝ᵥ ((O * W_gate) *ᵥ x) =
      (W_gate *ᵥ x) ⬝ᵥ (W_gate *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
  rw [hnorm, Matrix.mulVec_smul, Matrix.mulVec_smul]
  congr 1
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    ← Matrix.mul_assoc M_inv M W_up, hM, Matrix.one_mul]

#print axioms invCholCorr2_exact
#print axioms compensation_shadow_allocation_inversion_2x2
#print axioms rope_2d_conformal_dotProduct_invariance
#print axioms radial_block_swiglu_gl_ortho_invariance

end Gnomon.OperatorQuant
