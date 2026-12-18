/-
Copyright (c) 2026 Vör / Gnomon Project. All rights reserved.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Moment-Matched Attention Memory (`MMA.2` and `MMA.2b`)

Formalizes Theorems `MMA.2` (Exact Virtual-Slot Rank Lower Bound) and `MMA.2b`
(Exact Scale-Equivariant Gauge Invariance) from the Gnomon construction suite:
- `outerProd`, `weightedMean`, `crossCov`: Weighted centered cross-covariance matrix `C_vk`
  for `b` virtual slots `(p_j, k_j, v_j)`.
- `MMA.2` (`crossCov_finrank_le`, `mma_virtual_slot_lower_bound`):
  For any `b` virtual slots with `∑ j, p j = 1`, `rank(C_vk) ≤ b - 1` because the column space
  lies in the span of `{p_j • (v_j - vbar)}` whose sum vanishes identically. Consequently, any
  `b`-slot virtual cache matching a target cross-covariance `C_target` must satisfy
  `1 + rank(C_target) ≤ b`.
- `MMA.2b` (`mma_simplex_anchor_partition`, `mma_simplex_anchor_weights`,
  `mma_simplex_weightedMean_key`, `mma_simplex_weightedMean_value`, `mma_simplex_crossCov`,
  `mma_gauge_invariance`, `mma_diagonal_scale_invariance`):
  For any centered isotropic simplex frame `s`, any matrices `Bk, Bv`, and any invertible gauge
  matrix `D` (`D * D_inv = 1`), the gauge transform `Bk' = Bk * D_invᵀ`, `Bv' = Bv * D`
  (and in particular diagonal scaling `Bk' = Bk * diag(α⁻¹)`, `Bv' = Bv * diag(α)`) preserves
  identically:
  1. weighted mean key `kbar' = kbar`,
  2. weighted mean value `vbar' = vbar`,
  3. uniform-weight anchor partition `Z'(q0) = Z(q0)` (with `γ_j = log Z(q0) - log b - q0 · k'_j`),
  4. exact cross-covariance / local Jacobian `C_vk' = Bv' * Bk'ᵀ = Bv * Bkᵀ = C_vk`.
-/

namespace Vor.Gnomon.MomentMatchedAttention

open scoped BigOperators Matrix

section CrossCovRankBound

/-- Outer product `u wᵀ` as a `dv × dk` real matrix. -/
def outerProd {dv dk : Type*} (u : dv → ℝ) (w : dk → ℝ) : Matrix dv dk ℝ :=
  Matrix.of fun i j ↦ u i * w j

/-- Weighted mean `∑ j, p j • x j` of `b` vectors. -/
def weightedMean {b : ℕ} {d : Type*} (p : Fin b → ℝ) (x : Fin b → d → ℝ) : d → ℝ :=
  ∑ j : Fin b, p j • x j

/-- Weighted centered cross-covariance matrix
`C_vk = ∑ j : Fin b, p j • (v j - vbar)(k j - kbar)ᵀ`. -/
def crossCov {dv dk : Type*} {b : ℕ}
    (p : Fin b → ℝ) (k : Fin b → dk → ℝ) (v : Fin b → dv → ℝ) : Matrix dv dk ℝ :=
  ∑ j : Fin b, p j • outerProd (v j - weightedMean p v) (k j - weightedMean p k)

lemma crossCov_mulVec {dv dk : Type*} [Fintype dk] {b : ℕ}
    (p : Fin b → ℝ) (k : Fin b → dk → ℝ) (v : Fin b → dv → ℝ) (x : dk → ℝ) :
    (crossCov p k v).mulVec x =
      ∑ j : Fin b,
        (∑ c : dk, (k j c - weightedMean p k c) * x c) •
          (p j • (v j - weightedMean p v)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, crossCov, Matrix.sum_apply, Matrix.smul_apply,
    outerProd, Matrix.of_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
  calc
    ∑ c : dk, (∑ j : Fin b, p j * ((v j i - weightedMean p v i) *
        (k j c - weightedMean p k c))) * x c
      = ∑ c : dk, ∑ j : Fin b,
          p j * ((v j i - weightedMean p v i) * (k j c - weightedMean p k c)) * x c := by
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_mul ..
    _ = ∑ j : Fin b, ∑ c : dk,
          p j * ((v j i - weightedMean p v i) * (k j c - weightedMean p k c)) * x c :=
          Finset.sum_comm
    _ = ∑ j : Fin b,
          (∑ c : dk, (k j c - weightedMean p k c) * x c) *
            (p j * (v j i - weightedMean p v i)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ ↦ by ring

lemma sum_centered_weighted_eq_zero {dv : Type*} {b : ℕ}
    (p : Fin b → ℝ) (v : Fin b → dv → ℝ) (hp : ∑ j : Fin b, p j = 1) :
    ∑ j : Fin b, p j • (v j - weightedMean p v) = 0 := by
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp, one_smul]
  exact sub_self (weightedMean p v)

/-- Theorem `MMA.2` (Virtual-Slot Cross-Covariance Rank Bound):
For `b ≥ 1` virtual slots with normalized weights `∑ j, p j = 1`, the column space of the
centered cross-covariance matrix `C_vk` has dimension at most `b - 1`. -/
theorem crossCov_finrank_le {dv dk : Type*} [Fintype dk] {b : ℕ}
    (p : Fin b → ℝ) (k : Fin b → dk → ℝ) (v : Fin b → dv → ℝ)
    (hp : ∑ j : Fin b, p j = 1) :
    Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (crossCov p k v))) ≤ b - 1 := by
  classical
  have hb : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    subst hb0
    simp at hp
  let j0 : Fin b := ⟨0, hb⟩
  let u : Fin b → dv → ℝ := fun j ↦ p j • (v j - weightedMean p v)
  let S : Finset (dv → ℝ) := (Finset.univ.erase j0).image u
  have hsum0 : ∑ j : Fin b, u j = 0 := sum_centered_weighted_eq_zero p v hp
  have hu0_mem : u j0 ∈ Submodule.span ℝ (S : Set (dv → ℝ)) := by
    have hsplit : u j0 + ∑ j ∈ Finset.univ.erase j0, u j = 0 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      exact hsum0
    have hu0_eq : u j0 = - ∑ j ∈ Finset.univ.erase j0, u j := eq_neg_of_add_eq_zero_left hsplit
    rw [hu0_eq]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ ?_)
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem u hj))
  have hu_mem : ∀ j : Fin b, u j ∈ Submodule.span ℝ (S : Set (dv → ℝ)) := by
    intro j
    by_cases hj : j = j0
    · rw [hj]
      exact hu0_mem
    · refine Submodule.subset_span (Finset.mem_coe.mpr ?_)
      exact Finset.mem_image_of_mem u (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  have hrange : LinearMap.range (Matrix.mulVecLin (crossCov p k v)) ≤
      Submodule.span ℝ (S : Set (dv → ℝ)) := by
    rintro _ ⟨x, rfl⟩
    change (crossCov p k v).mulVec x ∈ Submodule.span ℝ (S : Set (dv → ℝ))
    rw [crossCov_mulVec]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hu_mem j)
  have hfin1 : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (crossCov p k v))) ≤
      Module.finrank ℝ (Submodule.span ℝ (S : Set (dv → ℝ))) :=
    Cardinal.toNat_le_toNat (Submodule.rank_mono hrange) (rank_span_of_finset S)
  have hfin2 : Module.finrank ℝ (Submodule.span ℝ (S : Set (dv → ℝ))) ≤ S.card :=
    finrank_span_finset_le_card S
  have hcard : S.card ≤ b - 1 := by
    calc
      S.card ≤ (Finset.univ.erase j0).card := Finset.card_image_le
      _ = b - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ j0)]
  exact hfin1.trans (hfin2.trans hcard)

/-- Theorem `MMA.2` (Exact Virtual-Slot Price Lower Bound):
Any `b`-slot virtual cache `(p, k, v)` with `∑ j, p j = 1` that matches a target
cross-covariance matrix `C_target` identically MUST satisfy `1 + rank(C_target) ≤ b`. -/
theorem mma_virtual_slot_lower_bound {dv dk : Type*} [Fintype dk] {b : ℕ}
    (p : Fin b → ℝ) (k : Fin b → dk → ℝ) (v : Fin b → dv → ℝ)
    (C_target : Matrix dv dk ℝ)
    (hp : ∑ j : Fin b, p j = 1)
    (hmatch : crossCov p k v = C_target) :
    1 + Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin C_target)) ≤ b := by
  have hb : 1 ≤ b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    subst hb0
    simp at hp
  have hrank := crossCov_finrank_le p k v hp
  rw [hmatch] at hrank
  omega

end CrossCovRankBound

section GaugeInvariance

/-- Centered isotropic simplex frame predicate on `b` vertices in `r → ℝ`:
`(1 / b) ∑ j, s j = 0` and `(1 / b) ∑ j, s j a * s j c = δ_{a, c}`. -/
structure IsCenteredIsotropicFrame {r : Type*} [DecidableEq r] {b : ℕ}
    (s : Fin b → r → ℝ) : Prop where
  /-- Frame has at least one slot (`b > 0`). -/
  pos_slots : 0 < b
  /-- Zero mean across slots: `(1 / b) ∑ j, s j a = 0`. -/
  centered : ∀ a : r, (b : ℝ)⁻¹ * ∑ j : Fin b, s j a = 0
  /-- Isotropic second moment: `(1 / b) ∑ j, s j a * s j c = δ_{a, c}`. -/
  isotropic : ∀ a c : r, (b : ℝ)⁻¹ * ∑ j : Fin b, s j a * s j c = if a = c then 1 else 0

/-- Uniform slot probability weights `p_j = 1 / b`. -/
noncomputable def unifWeights (b : ℕ) : Fin b → ℝ :=
  fun _ ↦ (b : ℝ)⁻¹

lemma sum_unifWeights {b : ℕ} (hb : 0 < b) : ∑ j : Fin b, unifWeights b j = 1 := by
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  simp [unifWeights, hbR]

/-- Virtual keys constructed from mean `kbar`, key factor `Bk`, and simplex frame `s`:
`k'_j = kbar + Bk s_j`. -/
def mmaKeys {dk r : Type*} [Fintype r] {b : ℕ}
    (kbar : dk → ℝ) (Bk : Matrix dk r ℝ) (s : Fin b → r → ℝ) :
    Fin b → dk → ℝ :=
  fun j ↦ kbar + Bk.mulVec (s j)

/-- Virtual values constructed from mean `vbar`, value factor `Bv`, and simplex frame `s`:
`v'_j = vbar + Bv s_j`. -/
def mmaValues {dv r : Type*} [Fintype r] {b : ℕ}
    (vbar : dv → ℝ) (Bv : Matrix dv r ℝ) (s : Fin b → r → ℝ) :
    Fin b → dv → ℝ :=
  fun j ↦ vbar + Bv.mulVec (s j)

/-- Anchor logit biases `γ_j = log Z(q0) - log b - q0 · k'_j`. -/
noncomputable def mmaLogitBias {dk : Type*} [Fintype dk] {b : ℕ}
    (Z0 : ℝ) (q0 : dk → ℝ) (k' : Fin b → dk → ℝ) : Fin b → ℝ :=
  fun j ↦ Real.log Z0 - Real.log (b : ℝ) - ∑ c : dk, q0 c * k' j c

/-- Partition function `Z'(q0) = ∑ j, exp(q0 · k'_j + γ_j)` evaluated at anchor `q0`. -/
noncomputable def anchorPartition {dk : Type*} [Fintype dk] {b : ℕ}
    (q0 : dk → ℝ) (k' : Fin b → dk → ℝ) (γ : Fin b → ℝ) : ℝ :=
  ∑ j : Fin b, Real.exp ((∑ c : dk, q0 c * k' j c) + γ j)

/-- Attention weight `π'_j(q0) = exp(q0 · k'_j + γ_j) / Z'(q0)` evaluated at anchor `q0`. -/
noncomputable def anchorWeight {dk : Type*} [Fintype dk] {b : ℕ}
    (q0 : dk → ℝ) (k' : Fin b → dk → ℝ) (γ : Fin b → ℝ) : Fin b → ℝ :=
  fun j ↦ Real.exp ((∑ c : dk, q0 c * k' j c) + γ j) / anchorPartition q0 k' γ

/-- Anchor partition identity: for any positive target partition `Z0 > 0` and any keys `k'`,
the logit bias `γ_j = log Z0 - log b - q0 · k'_j` reproduces `Z'(q0) = Z0` identically. -/
theorem mma_simplex_anchor_partition {dk : Type*} [Fintype dk] {b : ℕ}
    (hb : 0 < b) {Z0 : ℝ} (hZ0 : 0 < Z0)
    (q0 : dk → ℝ) (k' : Fin b → dk → ℝ) :
    anchorPartition q0 k' (mmaLogitBias Z0 q0 k') = Z0 := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hbne : (b : ℝ) ≠ 0 := ne_of_gt hbpos
  unfold anchorPartition mmaLogitBias
  have hterm : ∀ j : Fin b,
      Real.exp ((∑ c : dk, q0 c * k' j c) +
        (Real.log Z0 - Real.log (b : ℝ) - ∑ c : dk, q0 c * k' j c)) = Z0 / (b : ℝ) := by
    intro j
    have harg : (∑ c : dk, q0 c * k' j c) +
        (Real.log Z0 - Real.log (b : ℝ) - ∑ c : dk, q0 c * k' j c) =
        Real.log Z0 - Real.log (b : ℝ) := by ring
    rw [harg, Real.exp_sub, Real.exp_log hZ0, Real.exp_log hbpos]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ Z0 hbne

/-- Anchor weight identity: under `γ_j = log Z0 - log b - q0 · k'_j`, the anchor attention
weights are identically uniform (`π'_j(q0) = 1 / b`). -/
theorem mma_simplex_anchor_weights {dk : Type*} [Fintype dk] {b : ℕ}
    (hb : 0 < b) {Z0 : ℝ} (hZ0 : 0 < Z0)
    (q0 : dk → ℝ) (k' : Fin b → dk → ℝ) :
    anchorWeight q0 k' (mmaLogitBias Z0 q0 k') = unifWeights b := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hZne : Z0 ≠ 0 := ne_of_gt hZ0
  ext j
  unfold anchorWeight unifWeights
  rw [mma_simplex_anchor_partition hb hZ0 q0 k']
  unfold mmaLogitBias
  have harg : (∑ c : dk, q0 c * k' j c) +
      (Real.log Z0 - Real.log (b : ℝ) - ∑ c : dk, q0 c * k' j c) =
      Real.log Z0 - Real.log (b : ℝ) := by ring
  rw [harg, Real.exp_sub, Real.exp_log hZ0, Real.exp_log hbpos]
  field_simp [hZne, ne_of_gt hbpos]

/-- Simplex frame mean-key preservation: `weightedMean (1/b) (kbar + Bk s_j) = kbar`. -/
theorem mma_simplex_weightedMean_key {dk r : Type*} [Fintype r] [DecidableEq r] {b : ℕ}
    {s : Fin b → r → ℝ} (hs : IsCenteredIsotropicFrame s)
    (kbar : dk → ℝ) (Bk : Matrix dk r ℝ) :
    weightedMean (unifWeights b) (mmaKeys kbar Bk s) = kbar := by
  ext c
  have hsum1 := sum_unifWeights hs.pos_slots
  unfold weightedMean mmaKeys unifWeights
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  calc
    ∑ j : Fin b, (b : ℝ)⁻¹ * (kbar c + ∑ a : r, Bk c a * s j a)
      = (∑ j : Fin b, (b : ℝ)⁻¹ * kbar c) +
          ∑ j : Fin b, (b : ℝ)⁻¹ * ∑ a : r, Bk c a * s j a := by
          simp_rw [mul_add, Finset.sum_add_distrib]
    _ = (∑ j : Fin b, unifWeights b j) * kbar c +
          ∑ a : r, Bk c a * ((b : ℝ)⁻¹ * ∑ j : Fin b, s j a) := by
          congr 1
          · rw [Finset.sum_mul]; rfl
          · simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = kbar c := by
          simp [hsum1, hs.centered]

/-- Simplex frame mean-value preservation: `weightedMean (1/b) (vbar + Bv s_j) = vbar`. -/
theorem mma_simplex_weightedMean_value {dv r : Type*} [Fintype r] [DecidableEq r] {b : ℕ}
    {s : Fin b → r → ℝ} (hs : IsCenteredIsotropicFrame s)
    (vbar : dv → ℝ) (Bv : Matrix dv r ℝ) :
    weightedMean (unifWeights b) (mmaValues vbar Bv s) = vbar :=
  mma_simplex_weightedMean_key hs vbar Bv

/-- Simplex frame exact cross-covariance construction:
`crossCov (1/b) (kbar + Bk s) (vbar + Bv s) = Bv * Bkᵀ`. -/
theorem mma_simplex_crossCov {dv dk r : Type*} [Fintype r] [DecidableEq r] {b : ℕ}
    {s : Fin b → r → ℝ} (hs : IsCenteredIsotropicFrame s)
    (kbar : dk → ℝ) (vbar : dv → ℝ)
    (Bk : Matrix dk r ℝ) (Bv : Matrix dv r ℝ) :
    crossCov (unifWeights b) (mmaKeys kbar Bk s) (mmaValues vbar Bv s) = Bv * Bkᵀ := by
  ext i c
  unfold crossCov
  rw [mma_simplex_weightedMean_key hs kbar Bk, mma_simplex_weightedMean_value hs vbar Bv]
  simp only [Matrix.sum_apply, Matrix.smul_apply, outerProd, Matrix.of_apply,
    mmaKeys, mmaValues, add_sub_cancel_left, smul_eq_mul, unifWeights,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  calc
    ∑ j : Fin b, (b : ℝ)⁻¹ * ((∑ a : r, Bv i a * s j a) * (∑ d : r, Bk c d * s j d))
      = ∑ j : Fin b, ∑ a : r, ∑ d : r,
          (b : ℝ)⁻¹ * (Bv i a * s j a * (Bk c d * s j d)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
    _ = ∑ a : r, ∑ d : r, ∑ j : Fin b,
          (b : ℝ)⁻¹ * (Bv i a * s j a * (Bk c d * s j d)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ a : r, ∑ d : r,
          Bv i a * Bk c d * ((b : ℝ)⁻¹ * ∑ j : Fin b, s j a * s j d) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ a : r, ∑ d : r, Bv i a * Bk c d * (if a = d then 1 else 0) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
          rw [hs.isotropic a d]
    _ = ∑ a : r, Bv i a * Bk c a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp

/-- Theorem `MMA.2b` (Exact Scale-Equivariant Gauge Invariance):
For ANY centered isotropic simplex frame `s` and ANY invertible gauge matrix `D` with
`D * D_inv = 1`, replacing `(Bk, Bv)` with `(Bk * D_invᵀ, Bv * D)` preserves identically:
1. weighted mean key `kbar' = kbar`,
2. weighted mean value `vbar' = vbar`,
3. anchor partition `Z'(q0) = Z(q0)` (and uniform anchor weights `1 / b`),
4. exact cross-covariance / local Jacobian `C_vk' = Bv' * Bk'ᵀ = Bv * Bkᵀ = C_vk`. -/
theorem mma_gauge_invariance {dv dk r : Type*} [Fintype dk] [Fintype r] [DecidableEq r] {b : ℕ}
    {s : Fin b → r → ℝ} (hs : IsCenteredIsotropicFrame s)
    (kbar : dk → ℝ) (vbar : dv → ℝ)
    (Bk : Matrix dk r ℝ) (Bv : Matrix dv r ℝ)
    (D D_inv : Matrix r r ℝ) (hD : D * D_inv = 1)
    (q0 : dk → ℝ) {Z0 : ℝ} (hZ0 : 0 < Z0) :
    let Bk' := Bk * D_invᵀ
    let Bv' := Bv * D
    let kOrig := mmaKeys kbar Bk s
    let vOrig := mmaValues vbar Bv s
    let kNew := mmaKeys kbar Bk' s
    let vNew := mmaValues vbar Bv' s
    let γOrig := mmaLogitBias Z0 q0 kOrig
    let γNew := mmaLogitBias Z0 q0 kNew
    weightedMean (anchorWeight q0 kNew γNew) kNew = kbar ∧
    weightedMean (anchorWeight q0 kNew γNew) vNew = vbar ∧
    anchorPartition q0 kNew γNew = anchorPartition q0 kOrig γOrig ∧
    crossCov (anchorWeight q0 kNew γNew) kNew vNew =
      crossCov (anchorWeight q0 kOrig γOrig) kOrig vOrig ∧
    crossCov (anchorWeight q0 kNew γNew) kNew vNew = Bv * Bkᵀ := by
  intro Bk' Bv' kOrig vOrig kNew vNew γOrig γNew
  have hwNew : anchorWeight q0 kNew γNew = unifWeights b :=
    mma_simplex_anchor_weights hs.pos_slots hZ0 q0 kNew
  have hwOrig : anchorWeight q0 kOrig γOrig = unifWeights b :=
    mma_simplex_anchor_weights hs.pos_slots hZ0 q0 kOrig
  have hprod : Bv' * Bk'ᵀ = Bv * Bkᵀ := by
    calc
      Bv' * Bk'ᵀ = (Bv * D) * (Bk * D_invᵀ)ᵀ := rfl
      _ = (Bv * D) * ((D_invᵀ)ᵀ * Bkᵀ) := by rw [Matrix.transpose_mul]
      _ = (Bv * D) * (D_inv * Bkᵀ) := by rw [Matrix.transpose_transpose]
      _ = Bv * (D * D_inv) * Bkᵀ := by simp [Matrix.mul_assoc]
      _ = Bv * Bkᵀ := by rw [hD, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hwNew]
    exact mma_simplex_weightedMean_key hs kbar Bk'
  · rw [hwNew]
    exact mma_simplex_weightedMean_value hs vbar Bv'
  · rw [mma_simplex_anchor_partition hs.pos_slots hZ0 q0 kNew,
      mma_simplex_anchor_partition hs.pos_slots hZ0 q0 kOrig]
  · rw [hwNew, hwOrig,
      mma_simplex_crossCov hs kbar vbar Bk' Bv',
      mma_simplex_crossCov hs kbar vbar Bk Bv, hprod]
  · rw [hwNew, mma_simplex_crossCov hs kbar vbar Bk' Bv', hprod]

/-- Corollary of `MMA.2b` (Diagonal Scale-Equivariant Gauge Invariance):
For any nonzero diagonal scaling `α : r → ℝ` (`∀ i, α i ≠ 0`), setting
`Bk' = Bk * diag(α⁻¹)` and `Bv' = Bv * diag(α)` preserves all four MMA anchor invariants. -/
theorem mma_diagonal_scale_invariance {dv dk r : Type*}
    [Fintype dk] [Fintype r] [DecidableEq r] {b : ℕ}
    {s : Fin b → r → ℝ} (hs : IsCenteredIsotropicFrame s)
    (kbar : dk → ℝ) (vbar : dv → ℝ)
    (Bk : Matrix dk r ℝ) (Bv : Matrix dv r ℝ)
    (α : r → ℝ) (hα : ∀ i : r, α i ≠ 0)
    (q0 : dk → ℝ) {Z0 : ℝ} (hZ0 : 0 < Z0) :
    let Bk' := Bk * Matrix.diagonal (fun i ↦ (α i)⁻¹)
    let Bv' := Bv * Matrix.diagonal α
    let kOrig := mmaKeys kbar Bk s
    let vOrig := mmaValues vbar Bv s
    let kNew := mmaKeys kbar Bk' s
    let vNew := mmaValues vbar Bv' s
    let γOrig := mmaLogitBias Z0 q0 kOrig
    let γNew := mmaLogitBias Z0 q0 kNew
    weightedMean (anchorWeight q0 kNew γNew) kNew = kbar ∧
    weightedMean (anchorWeight q0 kNew γNew) vNew = vbar ∧
    anchorPartition q0 kNew γNew = anchorPartition q0 kOrig γOrig ∧
    crossCov (anchorWeight q0 kNew γNew) kNew vNew =
      crossCov (anchorWeight q0 kOrig γOrig) kOrig vOrig ∧
    crossCov (anchorWeight q0 kNew γNew) kNew vNew = Bv * Bkᵀ := by
  have hdiag : Matrix.diagonal α * Matrix.diagonal (fun i ↦ (α i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : r ↦ α i * (α i)⁻¹) = fun _ ↦ (1 : ℝ) := by
      ext i
      exact mul_inv_cancel₀ (hα i)
    rw [h1, Matrix.diagonal_one]
  have hT : (Matrix.diagonal (fun i ↦ (α i)⁻¹))ᵀ = Matrix.diagonal (fun i ↦ (α i)⁻¹) :=
    Matrix.diagonal_transpose _
  simpa [hT] using mma_gauge_invariance hs kbar vbar Bk Bv
    (Matrix.diagonal α) (Matrix.diagonal (fun i ↦ (α i)⁻¹)) hdiag q0 hZ0

end GaugeInvariance

end Vor.Gnomon.MomentMatchedAttention
