import TwoSignsCore
import TwoSignsGeometry
import TwoSignsSyzygy

/-!
# End-to-End Formalization of `TwoSigns` Part A: Unconditional Plane Dual-Code Minimum Weight

Machine-checks in Lean `v4.33.0` + Mathlib (zero `sorry`, standard axioms only):
1. `wordPoly` syzygy `∇(wordPoly w) = Q • Mvec` and invariant lift `Q = evalXZ L` for any dual codeword `w`.
2. Explicit `GL_3(K)` basis completion & pullback exact order `w_i - 1` along any marked line `ℓ_i = 0`.
3. Modulo-`q` separation along `X_0 = 0` (`H_r = 0` for `r < w_i - 1`, `H_{w_i - 1} ≠ 0`), giving
   `evalL L C b_j = 0` for `w_j ≥ 2` and translation invariance along `b_j` for `w_j = p - 1`.
4. Nonvanishing binary crossing form `f_i ≠ 0` (via `TwoSignsCore.mod_p_residue_separation`),
   weighted homogeneous bivariate root counting, scale averaging → `s = 2` (two opposite symbols),
   and multiplicity `≥ p - 2` at every `B`-crossing via Freshman's dream.
5. **Headline Theorems:**
   - `plane_dual_min_weight_lower_bound`: for EVERY odd prime power `q = p^e` and every nonzero
     dual codeword `w : Point2 K → ZMod p`, `(p - 1) * d ≥ (2 * p - 3) * q + p` and `2q - (q - p)/(p - 1) ≤ d`.
   - `plane_dual_two_symbols_at_equality`: for `q ≥ p^2` and `d ≤ 2q - (q - p)/(p - 1)`,
     `(symbolSet w).card = 2` (two opposite nonzero symbols).
   - `plane_dual_min_weight_exact`: combines lower bound + `exists_dual_codeword_of_weight_d0`.
-/

namespace Gnomon.TwoSigns

open MvPolynomial
open scoped BigOperators Classical

section LinearPullback

noncomputable section

variable {K : Type*} [Field K]

/-- Explicit 3×3 determinant without importing `Mathlib.LinearAlgebra.Matrix`. -/
def det3 (B : Fin 3 → Fin 3 → K) : K :=
  B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) -
  B 0 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0) +
  B 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0)

def matMul3 (A B : Fin 3 → Fin 3 → K) (i j : Fin 3) : K :=
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

def id3 (i j : Fin 3) : K := if i = j then 1 else 0

/-- Explicit completion of any nonzero vector `b : Vec3 K` to an invertible 3×3 pair `(A, B)`
with row `0` of `A` equal to `b`, `A * B = I`, `B * A = I`, and `det3 B ≠ 0`. -/
lemma exists_gl3_with_row0 {b : Vec3 K} (hb : b ≠ 0) :
    ∃ (A B : Fin 3 → Fin 3 → K),
      (∀ j : Fin 3, A 0 j = b j) ∧
      (∀ i j : Fin 3, matMul3 A B i j = id3 i j) ∧
      (∀ i j : Fin 3, matMul3 B A i j = id3 i j) ∧
      det3 B ≠ 0 := by
  by_cases h0 : b 0 ≠ 0
  · let A : Fin 3 → Fin 3 → K := fun i =>
      match i with | ⟨0, _⟩ => b | ⟨1, _⟩ => ![0, 1, 0] | ⟨2, _⟩ => ![0, 0, 1]
    let B : Fin 3 → Fin 3 → K := fun i =>
      match i with | ⟨0, _⟩ => ![(b 0)⁻¹, -b 1 / b 0, -b 2 / b 0] | ⟨1, _⟩ => ![0, 1, 0] | ⟨2, _⟩ => ![0, 0, 1]
    refine ⟨A, B, fun _ => rfl, ?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [A, B, matMul3, id3] <;> field_simp [h0] <;> ring
    · intro i j; fin_cases i <;> fin_cases j <;> simp [A, B, matMul3, id3] <;> field_simp [h0] <;> ring
    · have : det3 B = (b 0)⁻¹ := by simp [det3, B]
      rw [this]; exact inv_ne_zero h0
  · push Not at h0
    by_cases h1 : b 1 ≠ 0
    · let A : Fin 3 → Fin 3 → K := fun i =>
        match i with | ⟨0, _⟩ => b | ⟨1, _⟩ => ![1, 0, 0] | ⟨2, _⟩ => ![0, 0, 1]
      let B : Fin 3 → Fin 3 → K := fun i =>
        match i with | ⟨0, _⟩ => ![0, 1, 0] | ⟨1, _⟩ => ![(b 1)⁻¹, 0, -b 2 / b 1] | ⟨2, _⟩ => ![0, 0, 1]
      refine ⟨A, B, fun _ => rfl, ?_, ?_, ?_⟩
      · intro i j; fin_cases i <;> fin_cases j <;> (simp [A, B, matMul3, id3, h0, h1]; try field_simp [h1]; try ring)
      · intro i j; fin_cases i <;> fin_cases j <;> (simp [A, B, matMul3, id3, h0, h1]; try field_simp [h1]; try ring)
      · have : det3 B = -(b 1)⁻¹ := by simp [det3, B]
        rw [this]; exact neg_ne_zero.mpr (inv_ne_zero h1)
    · push Not at h1
      have h2 : b 2 ≠ 0 := by intro h2; apply hb; ext i; fin_cases i <;> assumption
      let A : Fin 3 → Fin 3 → K := fun i =>
        match i with | ⟨0, _⟩ => b | ⟨1, _⟩ => ![1, 0, 0] | ⟨2, _⟩ => ![0, 1, 0]
      let B : Fin 3 → Fin 3 → K := fun i =>
        match i with | ⟨0, _⟩ => ![0, 1, 0] | ⟨1, _⟩ => ![0, 0, 1] | ⟨2, _⟩ => ![(b 2)⁻¹, 0, 0]
      refine ⟨A, B, fun _ => rfl, ?_, ?_, ?_⟩
      · intro i j; fin_cases i <;> fin_cases j <;> (simp [A, B, matMul3, id3, h0, h1]; try field_simp [h2])
      · intro i j; fin_cases i <;> fin_cases j <;> (simp [A, B, matMul3, id3, h0, h1]; try field_simp [h2])
      · have : det3 B = (b 2)⁻¹ := by simp [det3, B]
        rw [this]; exact inv_ne_zero h2

/-- Cofactor identity for inverse 3×3 pairs `(A, B)`: `(B u) × (B v) = (det3 B) • Aᵀ (u × v)`. -/
lemma cross3_matVec_eq {R : Type*} [CommRing R] {A B : Fin 3 → Fin 3 → K} [Algebra K R]
    (_hAB : ∀ i j : Fin 3, matMul3 A B i j = id3 i j)
    (hBA : ∀ i j : Fin 3, matMul3 B A i j = id3 i j)
    (u v : Fin 3 → R) (i : Fin 3) :
    let Bu : Fin 3 → R := fun r => algebraMap K R (B r 0) * u 0 + algebraMap K R (B r 1) * u 1 + algebraMap K R (B r 2) * u 2
    let Bv : Fin 3 → R := fun r => algebraMap K R (B r 0) * v 0 + algebraMap K R (B r 1) * v 1 + algebraMap K R (B r 2) * v 2
    cross3 Bu Bv i =
      algebraMap K R (det3 B) *
        (algebraMap K R (A 0 i) * cross3 u v 0 +
         algebraMap K R (A 1 i) * cross3 u v 1 +
         algebraMap K R (A 2 i) * cross3 u v 2) := by
  -- First prove the scalar cofactor identity in `K`: `adj(B) j i = det3 B * A j i`!
  let adj : Fin 3 → Fin 3 → K := fun j i =>
    match j, i with
    | ⟨0, _⟩, ⟨0, _⟩ => B 1 1 * B 2 2 - B 1 2 * B 2 1
    | ⟨0, _⟩, ⟨1, _⟩ => -(B 0 1 * B 2 2 - B 0 2 * B 2 1)
    | ⟨0, _⟩, ⟨2, _⟩ => B 0 1 * B 1 2 - B 0 2 * B 1 1
    | ⟨1, _⟩, ⟨0, _⟩ => -(B 1 0 * B 2 2 - B 1 2 * B 2 0)
    | ⟨1, _⟩, ⟨1, _⟩ => B 0 0 * B 2 2 - B 0 2 * B 2 0
    | ⟨1, _⟩, ⟨2, _⟩ => -(B 0 0 * B 1 2 - B 0 2 * B 1 0)
    | ⟨2, _⟩, ⟨0, _⟩ => B 1 0 * B 2 1 - B 1 1 * B 2 0
    | ⟨2, _⟩, ⟨1, _⟩ => -(B 0 0 * B 2 1 - B 0 1 * B 2 0)
    | ⟨2, _⟩, ⟨2, _⟩ => B 0 0 * B 1 1 - B 0 1 * B 1 0
  have hadj_mul : ∀ j k : Fin 3, matMul3 adj B j k = det3 B * id3 j k := by
    intro j k; fin_cases j <;> fin_cases k <;> simp [adj, matMul3, det3, id3] <;> ring
  have hadj_eq : ∀ j i : Fin 3, adj j i = det3 B * A j i := by
    intro j i
    have h1 : matMul3 adj (fun r c => matMul3 B A r c) j i = adj j i := by
      rw [matMul3]; simp only [hBA, id3]; fin_cases i <;> simp
    have h2 : matMul3 adj (fun r c => matMul3 B A r c) j i =
        matMul3 (fun r c => matMul3 adj B r c) A j i := by
      simp only [matMul3]; ring
    rw [← h1, h2]
    rw [matMul3]; simp only [hadj_mul, id3]
    fin_cases j <;> simp
  have hcross_adj : ∀ k : Fin 3,
      let Bu : Fin 3 → R := fun r => algebraMap K R (B r 0) * u 0 + algebraMap K R (B r 1) * u 1 + algebraMap K R (B r 2) * u 2
      let Bv : Fin 3 → R := fun r => algebraMap K R (B r 0) * v 0 + algebraMap K R (B r 1) * v 1 + algebraMap K R (B r 2) * v 2
      cross3 Bu Bv k =
        algebraMap K R (adj 0 k) * cross3 u v 0 +
        algebraMap K R (adj 1 k) * cross3 u v 1 +
        algebraMap K R (adj 2 k) * cross3 u v 2 := by
    intro k
    dsimp only
    fin_cases k <;> (simp [cross3, adj]; ring)
  dsimp only
  rw [hcross_adj i, hadj_eq 0 i, hadj_eq 1 i, hadj_eq 2 i]
  simp only [map_mul]; ring

/-- Linear substitution `X i ↦ ∑ j, C (B i j) * X j` on `Poly3 K`. -/
def linSubst3 (B : Fin 3 → Fin 3 → K) : Poly3 K →+* Poly3 K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin 3 =>
    C (B i 0) * X 0 + C (B i 1) * X 1 + C (B i 2) * X 2

/-- Linear pullback on `R6 K = K[X, Z]`: `X ↦ B X`, `Z ↦ Aᵀ Z`. -/
def linSubst6 (B A : Fin 3 → Fin 3 → K) : R6 K →+* R6 K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin 6 =>
    match i with
    | ⟨0, _⟩ => C (B 0 0) * X 0 + C (B 0 1) * X 1 + C (B 0 2) * X 2
    | ⟨1, _⟩ => C (B 1 0) * X 0 + C (B 1 1) * X 1 + C (B 1 2) * X 2
    | ⟨2, _⟩ => C (B 2 0) * X 0 + C (B 2 1) * X 1 + C (B 2 2) * X 2
    | ⟨3, _⟩ => C (A 0 0) * X 3 + C (A 1 0) * X 4 + C (A 2 0) * X 5
    | ⟨4, _⟩ => C (A 0 1) * X 3 + C (A 1 1) * X 4 + C (A 2 1) * X 5
    | ⟨5, _⟩ => C (A 0 2) * X 3 + C (A 1 2) * X 4 + C (A 2 2) * X 5

lemma pderiv0_linSubst3 (B : Fin 3 → Fin 3 → K) (f : Poly3 K) :
    pderiv 0 (linSubst3 B f) =
      C (B 0 0) * linSubst3 B (pderiv 0 f) +
      C (B 1 0) * linSubst3 B (pderiv 1 f) +
      C (B 2 0) * linSubst3 B (pderiv 2 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linSubst3]
  | add g h hg hh => simp only [map_add, hg, hh]; ring
  | mul_X g i hg =>
    rw [map_mul, pderiv_mul, hg]
    simp only [pderiv_mul, map_add, map_mul, pderiv_X]
    fin_cases i <;> simp [linSubst3, pderiv_X] <;> ring

lemma linSubst3_Mvec [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {A B : Fin 3 → Fin 3 → K}
    (hAB : ∀ i j : Fin 3, matMul3 A B i j = id3 i j)
    (hBA : ∀ i j : Fin 3, matMul3 B A i j = id3 i j) (i : Fin 3) :
    linSubst3 B (Mvec K i) =
      C (det3 B) * (C (A 0 i) * Mvec K 0 + C (A 1 i) * Mvec K 1 + C (A 2 i) * Mvec K 2) := by
  let q := Fintype.card K
  have hpow_lin : ∀ r : Fin 3,
      (C (B r 0) * X 0 + C (B r 1) * X 1 + C (B r 2) * X 2 : Poly3 K) ^ q =
      C (B r 0) * X 0 ^ q + C (B r 1) * X 1 ^ q + C (B r 2) * X 2 ^ q := by
    intro r
    obtain ⟨e, _, he⟩ := FiniteField.card K p
    have hadd : ∀ (x y : Poly3 K), (x + y) ^ q = x ^ q + y ^ q := by
      let : CharP (Poly3 K) p := ⟨fun n => by
        rw [← map_natCast (C (σ := Fin 3)), C_eq_zero]; exact CharP.cast_eq_zero_iff K p n⟩
      intro x y; dsimp only [q]; rw [he]
      exact add_pow_char_pow x y p (e : ℕ)
    rw [hadd, hadd, mul_pow, mul_pow, mul_pow, ← map_pow, ← map_pow, ← map_pow,
      FiniteField.pow_card, FiniteField.pow_card, FiniteField.pow_card]
  dsimp only [q] at hpow_lin
  have hcross := cross3_matVec_eq (R := Poly3 K) hAB hBA
    (fun j => (X j : Poly3 K)) (fun j => (X j : Poly3 K) ^ q) i
  have hM_eq : ∀ j : Fin 3, cross3 (fun k => (X k : Poly3 K)) (fun k => (X k : Poly3 K) ^ q) j = Mvec K j := by
    intro j; fin_cases j <;> (dsimp only [cross3, Mvec, q]; simp)
  have hL_eq : linSubst3 B (Mvec K i) =
      cross3 (fun r => C (B r 0) * X 0 + C (B r 1) * X 1 + C (B r 2) * X 2)
        (fun r => C (B r 0) * X 0 ^ q + C (B r 1) * X 1 ^ q + C (B r 2) * X 2 ^ q) i := by
    fin_cases i <;> simp [Mvec, cross3, linSubst3, hpow_lin, q]
  rw [hL_eq]
  simpa only [algebraMap_eq, hM_eq] using hcross

lemma linSubst3_evalXZ_eq [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {A B : Fin 3 → Fin 3 → K}
    (hAB : ∀ i j : Fin 3, matMul3 A B i j = id3 i j)
    (hBA : ∀ i j : Fin 3, matMul3 B A i j = id3 i j)
    {L : R6 K} {n : ℕ} (hLn : ∀ m ∈ L.support, m 3 + m 4 + m 5 = n) :
    linSubst3 B (evalXZ L) = C (det3 B ^ n) * evalXZ (linSubst6 B A L) := by
  rw [L.as_sum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hmZ := hLn m hm
  rw [monomial_fin6_eq]
  simp only [map_mul, map_pow, evalXZ, linSubst3, linSubst6, eval₂Hom_C, eval₂Hom_X']
  have hM0 := linSubst3_Mvec (p := p) hAB hBA 0
  have hM1 := linSubst3_Mvec (p := p) hAB hBA 1
  have hM2 := linSubst3_Mvec (p := p) hAB hBA 2
  simp only [linSubst3] at hM0 hM1 hM2
  rw [hM0, hM1, hM2]
  simp only [mul_pow, map_add, map_mul, eval₂Hom_C, eval₂Hom_X', ← map_pow]
  have hpow : det3 B ^ m 3 * det3 B ^ m 4 * det3 B ^ m 5 = det3 B ^ n := by
    rw [← pow_add, ← pow_add, hmZ]
  calc C (L.coeff m) *
        ((C (B 0 0) * X 0 + C (B 0 1) * X 1 + C (B 0 2) * X 2) ^ m 0 *
         (C (B 1 0) * X 0 + C (B 1 1) * X 1 + C (B 1 2) * X 2) ^ m 1 *
         (C (B 2 0) * X 0 + C (B 2 1) * X 1 + C (B 2 2) * X 2) ^ m 2 *
         (C (det3 B ^ m 3) * (C (A 0 0) * Mvec K 0 + C (A 1 0) * Mvec K 1 + C (A 2 0) * Mvec K 2) ^ m 3) *
         (C (det3 B ^ m 4) * (C (A 0 1) * Mvec K 0 + C (A 1 1) * Mvec K 1 + C (A 2 1) * Mvec K 2) ^ m 4) *
         (C (det3 B ^ m 5) * (C (A 0 2) * Mvec K 0 + C (A 1 2) * Mvec K 1 + C (A 2 2) * Mvec K 2) ^ m 5))
      = C (det3 B ^ m 3 * det3 B ^ m 4 * det3 B ^ m 5) *
        (C (L.coeff m) *
         ((C (B 0 0) * X 0 + C (B 0 1) * X 1 + C (B 0 2) * X 2) ^ m 0 *
          (C (B 1 0) * X 0 + C (B 1 1) * X 1 + C (B 1 2) * X 2) ^ m 1 *
          (C (B 2 0) * X 0 + C (B 2 1) * X 1 + C (B 2 2) * X 2) ^ m 2 *
          (C (A 0 0) * Mvec K 0 + C (A 1 0) * Mvec K 1 + C (A 2 0) * Mvec K 2) ^ m 3 *
          (C (A 0 1) * Mvec K 0 + C (A 1 1) * Mvec K 1 + C (A 2 1) * Mvec K 2) ^ m 4 *
          (C (A 0 2) * Mvec K 0 + C (A 1 2) * Mvec K 1 + C (A 2 2) * Mvec K 2) ^ m 5)) := by
          simp only [map_mul]; ring
    _ = _ := by rw [hpow]

/-- `linSubst6 B A` preserves the exact `(Z-deg = n, p-divisible X-exponents, X-deg = D)` support invariants! -/
lemma linSubst6_support_inv {p : ℕ} [Fact p.Prime] [CharP K p]
    (B A : Fin 3 → Fin 3 → K) {L : R6 K} {n D : ℕ}
    (hL : ∀ m ∈ L.support, m 3 + m 4 + m 5 = n ∧ p ∣ m 0 ∧ p ∣ m 1 ∧ p ∣ m 2 ∧ m 0 + m 1 + m 2 = D) :
    ∀ s ∈ (linSubst6 B A L).support,
      s 3 + s 4 + s 5 = n ∧ p ∣ s 0 ∧ p ∣ s 1 ∧ p ∣ s 2 ∧ s 0 + s 1 + s 2 = D := by
  have hmul : ∀ (P Q : R6 K) (d1 d2 z1 z2 : ℕ),
      (∀ s ∈ P.support, s 3 + s 4 + s 5 = z1 ∧ p ∣ s 0 ∧ p ∣ s 1 ∧ p ∣ s 2 ∧ s 0 + s 1 + s 2 = d1) →
      (∀ s ∈ Q.support, s 3 + s 4 + s 5 = z2 ∧ p ∣ s 0 ∧ p ∣ s 1 ∧ p ∣ s 2 ∧ s 0 + s 1 + s 2 = d2) →
      ∀ s ∈ (P * Q).support, s 3 + s 4 + s 5 = z1 + z2 ∧ p ∣ s 0 ∧ p ∣ s 1 ∧ p ∣ s 2 ∧ s 0 + s 1 + s 2 = d1 + d2 := by
    intro P Q d1 d2 z1 z2 hP hQ s hs
    have hne := MvPolynomial.mem_support_iff.mp hs
    rw [MvPolynomial.coeff_mul] at hne
    obtain ⟨⟨u, v⟩, huv, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hu := hP u (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne'))
    have hv := hQ v (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne'))
    rw [← Finset.mem_antidiagonal.mp huv]
    exact ⟨by simp; omega, dvd_add hu.2.1 hv.2.1, dvd_add hu.2.2.1 hv.2.2.1,
      dvd_add hu.2.2.2.1 hv.2.2.2.1, by simp; omega⟩
  have hpow : ∀ (P : R6 K) (d z k : ℕ),
      (∀ s ∈ P.support, s 3 + s 4 + s 5 = z ∧ p ∣ s 0 ∧ p ∣ s 1 ∧ p ∣ s 2 ∧ s 0 + s 1 + s 2 = d) →
      ∀ s ∈ (P ^ k).support, s 3 + s 4 + s 5 = k * z ∧ p ∣ s 0 ∧ p ∣ s 1 ∧ p ∣ s 2 ∧ s 0 + s 1 + s 2 = k * d := by
    intro P d z k hP
    induction k with
    | zero =>
      intro s hs; have hne := MvPolynomial.mem_support_iff.mp hs
      rw [pow_zero, show (1 : R6 K) = monomial 0 1 from rfl, coeff_monomial] at hne
      by_cases h0 : (0 : Fin 6 →₀ ℕ) = s
      · subst h0; simp
      · rw [if_neg h0] at hne; exact absurd rfl hne
    | succ k ih =>
      intro s hs; rw [pow_succ] at hs
      have h1 := hmul _ _ _ _ _ _ ih hP s hs
      exact ⟨by nlinarith, h1.2.1, h1.2.2.1, h1.2.2.2.1, by nlinarith⟩
  have hXpow : ∀ (r : Fin 3),
      ∀ s ∈ ((C (B r 0) * X 0 + C (B r 1) * X 1 + C (B r 2) * X 2 : R6 K) ^ p).support,
        s 3 + s 4 + s 5 = 0 ∧ p ∣ s 0 ∧ p ∣ s 1 ∧ p ∣ s 2 ∧ s 0 + s 1 + s 2 = p := by
    intro r s hs
    have hfresh : (C (B r 0) * X 0 + C (B r 1) * X 1 + C (B r 2) * X 2 : R6 K) ^ p =
        monomial (Finsupp.single 0 p) (B r 0 ^ p) +
        monomial (Finsupp.single 1 p) (B r 1 ^ p) +
        monomial (Finsupp.single 2 p) (B r 2 ^ p) := by
      let : CharP (R6 K) p := ⟨fun n => by
        rw [← map_natCast (C (σ := Fin 6)), C_eq_zero]; exact CharP.cast_eq_zero_iff K p n⟩
      rw [add_pow_char, add_pow_char, mul_pow, mul_pow, mul_pow,
        ← map_pow, ← map_pow, ← map_pow, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
        C_mul_monomial, C_mul_monomial, C_mul_monomial, mul_one, mul_one, mul_one]
    have hne := MvPolynomial.mem_support_iff.mp hs
    rw [hfresh, coeff_add, coeff_add, coeff_monomial, coeff_monomial, coeff_monomial] at hne
    by_cases h0 : Finsupp.single (0 : Fin 6) p = s
    · subst h0; simp
    · by_cases h1 : Finsupp.single (1 : Fin 6) p = s
      · subst h1; simp
      · by_cases h2 : Finsupp.single (2 : Fin 6) p = s
        · subst h2; simp
        · rw [if_neg h0, if_neg h1, if_neg h2] at hne; simp at hne
  have hZlin : ∀ (r : Fin 3),
      ∀ s ∈ (C (A 0 r) * X 3 + C (A 1 r) * X 4 + C (A 2 r) * X 5 : R6 K).support,
        s 3 + s 4 + s 5 = 1 ∧ p ∣ s 0 ∧ p ∣ s 1 ∧ p ∣ s 2 ∧ s 0 + s 1 + s 2 = 0 := by
    intro r s hs
    have heq : (C (A 0 r) * X 3 + C (A 1 r) * X 4 + C (A 2 r) * X 5 : R6 K) =
        monomial (Finsupp.single 3 1) (A 0 r) + monomial (Finsupp.single 4 1) (A 1 r) +
        monomial (Finsupp.single 5 1) (A 2 r) := by
      simp only [show ∀ i : Fin 6, (X i : R6 K) = monomial (Finsupp.single i 1) 1 from fun _ => rfl,
        C_mul_monomial, mul_one]
    have hne := MvPolynomial.mem_support_iff.mp hs
    rw [heq, coeff_add, coeff_add, coeff_monomial, coeff_monomial, coeff_monomial] at hne
    by_cases h0 : Finsupp.single (3 : Fin 6) 1 = s
    · subst h0; simp
    · by_cases h1 : Finsupp.single (4 : Fin 6) 1 = s
      · subst h1; simp
      · by_cases h2 : Finsupp.single (5 : Fin 6) 1 = s
        · subst h2; simp
        · rw [if_neg h0, if_neg h1, if_neg h2] at hne; simp at hne
  intro s hs
  have hne := MvPolynomial.mem_support_iff.mp hs
  rw [L.as_sum, map_sum, coeff_sum] at hne
  obtain ⟨m, hm, hmn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have ⟨hmZ, h0p, h1p, h2p, hmD⟩ := hL m hm
  rcases h0p with ⟨k0, hk0⟩; rcases h1p with ⟨k1, hk1⟩; rcases h2p with ⟨k2, hk2⟩
  rw [monomial_fin6_eq, map_mul, linSubst6, eval₂Hom_C, coeff_C_mul] at hmn
  have hs' : s ∈ (linSubst6 B A (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 * X 3 ^ m 3 * X 4 ^ m 4 * X 5 ^ m 5)).support :=
    MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hmn)
  simp only [map_mul, map_pow, linSubst6, eval₂Hom_X', hk0, hk1, hk2, pow_mul] at hs'
  have p0 := hpow _ p 0 k0 (hXpow 0)
  have p1 := hpow _ p 0 k1 (hXpow 1)
  have p2 := hpow _ p 0 k2 (hXpow 2)
  have p3 := hpow _ 0 1 (m 3) (hZlin 0)
  have p4 := hpow _ 0 1 (m 4) (hZlin 1)
  have p5 := hpow _ 0 1 (m 5) (hZlin 2)
  have q1 := hmul _ _ _ _ _ _ p0 p1
  have q2 := hmul _ _ _ _ _ _ q1 p2
  have q3 := hmul _ _ _ _ _ _ q2 p3
  have q4 := hmul _ _ _ _ _ _ q3 p4
  have res := hmul _ _ _ _ _ _ q4 p5 s hs'
  refine ⟨by linarith [res.1, hmZ], res.2.1, res.2.2.1, res.2.2.2.1, by nlinarith [res.2.2.2.2, hk0, hk1, hk2, hmD]⟩

end

end LinearPullback

/-! ## Codeword Polynomial Syzygy, Modulo-`q` Crossing Expansion & Bivariate Root Bounds -/

section CrossingAndBounds

noncomputable section

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]

def linForm (b : Vec3 K) : Poly3 K :=
  C (b 0) * X 0 + C (b 1) * X 1 + C (b 2) * X 2

omit [Fintype K] in
lemma pderiv_linForm (b : Vec3 K) (j : Fin 3) : pderiv j (linForm b) = C (b j) := by
  fin_cases j <;> simp [linForm, pderiv_X]

omit [Fintype K] in
lemma linForm_isHomogeneous (b : Vec3 K) : (linForm b).IsHomogeneous 1 := by
  have hcm : ∀ (c : K) (i : Fin 3), (C c * X i : Poly3 K).IsHomogeneous 1 := fun c i => by
    simpa using (isHomogeneous_C (Fin 3) c).mul (isHomogeneous_X K i)
  exact ((hcm (b 0) 0).add (hcm (b 1) 1)).add (hcm (b 2) 2)

include p in
lemma linForm_pow_card (b : Vec3 K) :
    (linForm b) ^ Fintype.card K =
      C (b 0) * X 0 ^ Fintype.card K + C (b 1) * X 1 ^ Fintype.card K + C (b 2) * X 2 ^ Fintype.card K := by
  obtain ⟨e, _, he⟩ := FiniteField.card K p
  have hadd : ∀ x y : Poly3 K, (x + y) ^ Fintype.card K = x ^ Fintype.card K + y ^ Fintype.card K := by
    let : CharP (Poly3 K) p := ⟨fun n => by
      rw [← map_natCast (C (σ := Fin 3)), C_eq_zero]; exact CharP.cast_eq_zero_iff K p n⟩
    intro x y; rw [he]; exact add_pow_char_pow x y p (e : ℕ)
  rw [linForm, hadd, hadd, mul_pow, mul_pow, mul_pow, ← map_pow, ← map_pow, ← map_pow,
    FiniteField.pow_card, FiniteField.pow_card, FiniteField.pow_card]

/-- Codeword product polynomial `P = ∏_{P ∈ supp w} (b_P · X)^{wt(P)}`. -/
def wordPoly (w : Point2 K → ZMod p) : Poly3 K :=
  ∏ P ∈ wordSupp w, (linForm (repVec P)) ^ (intWeight w P)

omit [Fintype K] in
lemma pderiv_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Poly3 K) (j : Fin 3) :
    pderiv j (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ k ∈ s.erase i, f k) * pderiv j (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i hi
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring

/-- **Codeword Syzygy & Invariant Lift:** For any dual codeword `w` with a weight-1 point `P₀` and
`0 ≤ D := weightedExcess w`, there exist `Q` and `L ∈ R6 K` with `∇(wordPoly w) = Q • Mvec`,
`evalXZ L = Q`, and exact `X_0`-order `wt(P_i) - 1` under every `GL_3` pullback sending `b_i ↦ e_0`! -/
theorem codeword_syzygy_and_lift (hp3 : 3 ≤ p) (hq : p * p ≤ Fintype.card K)
    {w : Point2 K → ZMod p} (hw : IsDualCodeword w)
    {P₀ : Point2 K} (hP₀ : w P₀ = 1) :
    let D := (weightedExcess w).toNat
    ∃ (Q : Poly3 K) (L : R6 K),
      (∀ j : Fin 3, pderiv j (wordPoly w) = Q * Mvec K j) ∧
      (∀ m ∈ L.support, m 3 + m 4 + m 5 = p - 2 ∧
        p ∣ m 0 ∧ p ∣ m 1 ∧ p ∣ m 2 ∧ m 0 + m 1 + m 2 = D) ∧
      evalXZ L = Q := by
  have ⟨hD0, hDdvd⟩ := weightedExcess_nonneg_and_dvd hw hP₀
  let D : ℕ := (weightedExcess w).toNat
  have hDint : (D : ℤ) = weightedExcess w := Int.toNat_of_nonneg hD0
  have hD_p : p ∣ D := by
    have : (p : ℤ) ∣ (D : ℤ) := hDint ▸ hDdvd
    exact_mod_cast this
  have hsum_wt : ∑ P ∈ wordSupp w, intWeight w P = (p - 1) * Fintype.card K + p + D := by
    have h1 : (∑ P ∈ wordSupp w, (intWeight w P : ℤ)) =
        ((p : ℤ) - 1) * (Fintype.card K : ℤ) + (p : ℤ) + (D : ℤ) := by
      rw [hDint]; unfold weightedExcess; ring
    have hcast : ((∑ P ∈ wordSupp w, intWeight w P : ℕ) : ℤ) = ∑ P ∈ wordSupp w, (intWeight w P : ℤ) := by
      push_cast; rfl
    zify [show 1 ≤ p by omega]; linarith
  -- Homogeneity of `wordPoly w`
  have hP_hom : (wordPoly w).IsHomogeneous ((p - 1) * Fintype.card K + p + D) := by
    rw [← hsum_wt, wordPoly]
    have hprod_hom : ∀ (s : Finset (Point2 K)),
        (∏ P ∈ s, (linForm (repVec P)) ^ intWeight w P).IsHomogeneous (∑ P ∈ s, intWeight w P) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using isHomogeneous_one (Fin 3) K
      | insert a t ha iht =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have ha_hom : ((linForm (repVec a)) ^ intWeight w a).IsHomogeneous (intWeight w a) := by
          simpa using (linForm_isHomogeneous (repVec a)).pow (intWeight w a)
        exact ha_hom.mul iht
    exact hprod_hom (wordSupp w)
  -- `X · ∇P = 0` by Euler!
  have hX_dot : X 0 * pderiv 0 (wordPoly w) + X 1 * pderiv 1 (wordPoly w) + X 2 * pderiv 2 (wordPoly w) = 0 := by
    rw [euler_homog (K := K) hP_hom]
    have hN0 : (((p - 1) * Fintype.card K + p + D : ℕ) : K) = 0 := by
      apply (CharP.cast_eq_zero_iff K p _).mpr
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right (card_dvd_char (K := K) (p := p)) _) (dvd_refl p)) hD_p
    rw [hN0, map_zero, zero_mul]
  -- `X^{[q]} · ∇P = 0` via `mvpoly_eq_zero_of_eval_eq_zero`!
  have hY_dot : X 0 ^ Fintype.card K * pderiv 0 (wordPoly w) +
      X 1 ^ Fintype.card K * pderiv 1 (wordPoly w) +
      X 2 ^ Fintype.card K * pderiv 2 (wordPoly w) = 0 := by
    let S : Poly3 K :=
      ∑ P ∈ wordSupp w, C ((intWeight w P : ℕ) : K) * (linForm (repVec P)) ^ (Fintype.card K - 1)
    have hY_eq : X 0 ^ Fintype.card K * pderiv 0 (wordPoly w) +
        X 1 ^ Fintype.card K * pderiv 1 (wordPoly w) +
        X 2 ^ Fintype.card K * pderiv 2 (wordPoly w) = wordPoly w * S := by
      have hpj : ∀ j : Fin 3, pderiv j (wordPoly w) =
          ∑ P ∈ wordSupp w, (∏ R ∈ (wordSupp w).erase P, (linForm (repVec R)) ^ intWeight w R) *
            (C ((intWeight w P : ℕ) : K) * (linForm (repVec P)) ^ (intWeight w P - 1) * C (repVec P j)) := by
        intro j
        rw [wordPoly, pderiv_finset_prod]
        apply Finset.sum_congr rfl
        intro P _
        apply congrArg ((∏ R ∈ (wordSupp w).erase P, (linForm (repVec R)) ^ intWeight w R) * ·)
        rw [pderiv_pow, pderiv_linForm, map_natCast]
      rw [hpj 0, hpj 1, hpj 2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro P hP
      have hwt_pos : 1 ≤ intWeight w P := intWeight_pos_of_mem_supp hP
      have hsplitP : wordPoly w = (∏ R ∈ (wordSupp w).erase P, (linForm (repVec R)) ^ intWeight w R) *
          (linForm (repVec P)) ^ intWeight w P := by
        rw [wordPoly, ← Finset.mul_prod_erase _ _ hP, mul_comm]
      have hpow_combine : (linForm (repVec P)) ^ (intWeight w P - 1) * (linForm (repVec P)) ^ Fintype.card K =
          (linForm (repVec P)) ^ intWeight w P * (linForm (repVec P)) ^ (Fintype.card K - 1) := by
        rw [← pow_add, ← pow_add]
        congr 1; have := Fintype.one_lt_card (α := K); omega
      rw [hsplitP]
      calc X 0 ^ Fintype.card K *
            ((∏ R ∈ (wordSupp w).erase P, linForm (repVec R) ^ intWeight w R) *
              (C (intWeight w P : K) * linForm (repVec P) ^ (intWeight w P - 1) * C (repVec P 0))) +
          X 1 ^ Fintype.card K *
            ((∏ R ∈ (wordSupp w).erase P, linForm (repVec R) ^ intWeight w R) *
              (C (intWeight w P : K) * linForm (repVec P) ^ (intWeight w P - 1) * C (repVec P 1))) +
          X 2 ^ Fintype.card K *
            ((∏ R ∈ (wordSupp w).erase P, linForm (repVec R) ^ intWeight w R) *
              (C (intWeight w P : K) * linForm (repVec P) ^ (intWeight w P - 1) * C (repVec P 2)))
        = (∏ R ∈ (wordSupp w).erase P, linForm (repVec R) ^ intWeight w R) * C (intWeight w P : K) *
            (linForm (repVec P) ^ (intWeight w P - 1) *
              (C (repVec P 0) * X 0 ^ Fintype.card K + C (repVec P 1) * X 1 ^ Fintype.card K +
               C (repVec P 2) * X 2 ^ Fintype.card K)) := by ring
        _ = (∏ R ∈ (wordSupp w).erase P, linForm (repVec R) ^ intWeight w R) * C (intWeight w P : K) *
            (linForm (repVec P) ^ intWeight w P * linForm (repVec P) ^ (Fintype.card K - 1)) := by
            rw [← linForm_pow_card (p := p), hpow_combine]
        _ = _ := by ring
    have hS0 : S = 0 := by
      have hSdeg : ∀ j : Fin 3, S.degreeOf j < Fintype.card K := by
        intro j
        have htot : S.totalDegree ≤ Fintype.card K - 1 := by
          apply (MvPolynomial.totalDegree_finsetSum _ _).trans
          rw [Finset.sup_le_iff]
          intro P _
          apply (MvPolynomial.totalDegree_mul _ _).trans
          rw [MvPolynomial.totalDegree_C, zero_add]
          apply (MvPolynomial.totalDegree_pow _ _).trans
          have h1 : (linForm (repVec P)).totalDegree ≤ 1 := by
            have hcm : ∀ (c : K) (i : Fin 3), (C c * X i : Poly3 K).totalDegree ≤ 1 := fun c i =>
              (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
            exact (MvPolynomial.totalDegree_add _ _).trans (max_le
              ((MvPolynomial.totalDegree_add _ _).trans (max_le (hcm _ 0) (hcm _ 1))) (hcm _ 2))
          nlinarith
        have hle := (MvPolynomial.degreeOf_le_totalDegree S j).trans htot
        have := Fintype.one_lt_card (α := K); omega
      apply mvpoly_eq_zero_of_eval_eq_zero S hSdeg
      intro x
      simp only [S, map_sum, map_mul, eval_C, map_pow]
      by_cases hx0 : x = 0
      · subst hx0
        apply Finset.sum_eq_zero; intro P _
        have : eval (0 : Vec3 K) (linForm (repVec P)) = 0 := by simp [linForm]
        rw [this, zero_pow (by have := Fintype.one_lt_card (α := K); omega), mul_zero]
      · let L : Line2 K := mkLine hx0
        let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
        have hφ_wt : ∀ P : Point2 K, ((intWeight w P : ℕ) : K) = φ (w P) := by
          intro P; simp [intWeight, φ]
        have hterm : ∀ P ∈ wordSupp w,
            ((intWeight w P : ℕ) : K) * (eval x (linForm (repVec P))) ^ (Fintype.card K - 1) =
            φ (w P) - φ (if P.1 ≤ L.1 then w P else 0) := by
          intro P _
          have hev : eval x (linForm (repVec P)) = dot3 x (repVec P) := by
            simp [linForm, dot3]; ring
          have hinc : P.1 ≤ L.1 ↔ dot3 x (repVec P) = 0 := by
            conv_lhs => rw [← mkPoint_repVec P]
            exact mkPoint_le_mkLine_iff (repVec_ne_zero P) hx0
          rw [hφ_wt, hev]
          by_cases hPL : P.1 ≤ L.1
          · rw [if_pos hPL, hinc.mp hPL, zero_pow (by have := Fintype.one_lt_card (α := K); omega),
              mul_zero, sub_self]
          · have hne : dot3 x (repVec P) ≠ 0 := fun h0 => hPL (hinc.mpr h0)
            rw [if_neg hPL, FiniteField.pow_card_sub_one_eq_one _ hne, mul_one, map_zero, sub_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← map_sum, ← map_sum]
        have htot1 : ∑ P ∈ wordSupp w, w P = 0 := by
          rw [Finset.sum_subset (Finset.subset_univ _)]
          · exact total_word_sum_zero hw
          · intro P _ hnot; by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        have htot2 : ∑ P ∈ wordSupp w, (if P.1 ≤ L.1 then w P else 0) = 0 := by
          rw [Finset.sum_subset (Finset.subset_univ _)]
          · exact hw L
          · intro P _ hnot
            have h0 : w P = 0 := by by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            simp [h0]
        rw [htot1, htot2, map_zero, sub_self]
    rw [hY_eq, hS0, mul_zero]
  -- Obtain `Q` from `syzygy_of_orthog_X_Y`!
  obtain ⟨Q, hQ⟩ := syzygy_of_orthog_X_Y (fun j => pderiv j (wordPoly w)) hX_dot hY_dot
  -- Check `Q.IsHomogeneous ((p - 2) * (q + 1) + D)`
  have hQhom : Q.IsHomogeneous ((p - 2) * (Fintype.card K + 1) + D) := by
    have hP0_hom : (pderiv 0 (wordPoly w)).IsHomogeneous ((p - 2) * (Fintype.card K + 1) + D + (Fintype.card K + 1)) := by
      have hdeg_eq : (p - 1) * Fintype.card K + p + D =
          ((p - 2) * (Fintype.card K + 1) + D + (Fintype.card K + 1)) + 1 := by
        zify [show 1 ≤ p by omega, show 2 ≤ p by omega]; ring
      rw [hdeg_eq] at hP_hom
      -- `pderiv 0` drops degree by `1`!
      intro d hd
      rw [finsupp_weight_one_eq_degree]
      by_contra hne
      rw [(wordPoly w).as_sum, map_sum, coeff_sum] at hd
      obtain ⟨s, hs, hsn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [pderiv_monomial, coeff_monomial] at hsn
      split_ifs at hsn with heq
      · have hs0 : s 0 ≠ 0 := by intro h0; simp [h0] at hsn
        have hsdeg : s.degree = ((p - 2) * (Fintype.card K + 1) + D + (Fintype.card K + 1)) + 1 := by
          by_contra hne'; exact (MvPolynomial.mem_support_iff.mp hs) (hP_hom.coeff_eq_zero hne')
        have hddeg : d.degree + 1 = s.degree := by
          rw [← heq, finsupp_degree_fin3, finsupp_degree_fin3]
          simp
          omega
        omega
      · exact absurd rfl hsn
    have hM0_hom : (Mvec K 0).IsHomogeneous (Fintype.card K + 1) := by
      have h1 : (X 1 * X 2 ^ Fintype.card K : Poly3 K).IsHomogeneous (Fintype.card K + 1) := by
        rw [add_comm]
        exact (isHomogeneous_X K 1).mul (by simpa using (isHomogeneous_X K 2).pow (Fintype.card K))
      have h2 : (X 2 * X 1 ^ Fintype.card K : Poly3 K).IsHomogeneous (Fintype.card K + 1) := by
        rw [add_comm]
        exact (isHomogeneous_X K 2).mul (by simpa using (isHomogeneous_X K 1).pow (Fintype.card K))
      have h2' : (C (-1 : K) * (X 2 * X 1 ^ Fintype.card K) : Poly3 K).IsHomogeneous (Fintype.card K + 1) := by
        simpa using (isHomogeneous_C (Fin 3) (-1 : K)).mul h2
      simpa [Mvec, sub_eq_add_neg] using h1.add h2'
    exact isHomogeneous_of_mul hP0_hom hM0_hom Mvec_ne_zero.1 (hQ 0)
  obtain ⟨L, hLsupp, hLeval⟩ := exists_invariant_L hp3 hq hD_p hQ hQhom
  exact ⟨Q, L, hQ, hLsupp, hLeval⟩

/-- Exact `X 0`-divisibility order of `linSubst3 B Q` when row `0` of `A` is `repVec P_i`. -/
lemma pullback_exact_order_X0 {w : Point2 K → ZMod p} {Q : Poly3 K}
    (hQ : ∀ j : Fin 3, pderiv j (wordPoly w) = Q * Mvec K j)
    {P_i : Point2 K} (hPi : P_i ∈ wordSupp w)
    {A B : Fin 3 → Fin 3 → K}
    (hrow0 : ∀ j : Fin 3, A 0 j = repVec P_i j)
    (hAB : ∀ i j : Fin 3, matMul3 A B i j = id3 i j)
    (hBA : ∀ i j : Fin 3, matMul3 B A i j = id3 i j)
    (hdet : det3 B ≠ 0) :
    (X 0 : Poly3 K) ^ (intWeight w P_i - 1) ∣ linSubst3 B Q ∧
    ¬ ((X 0 : Poly3 K) ^ (intWeight w P_i) ∣ linSubst3 B Q) := by
  -- Check `linSubst3 B (linForm (repVec P_i)) = X 0`
  have hlin_i : linSubst3 B (linForm (repVec P_i)) = X 0 := by
    simp only [linForm, map_add, map_mul, linSubst3, eval₂Hom_C, eval₂Hom_X']
    have h0 := hAB 0 0; have h1 := hAB 0 1; have h2 := hAB 0 2
    simp only [matMul3, id3, hrow0] at h0 h1 h2
    calc (C (repVec P_i 0) : Poly3 K) * (C (B 0 0) * X 0 + C (B 0 1) * X 1 + C (B 0 2) * X 2) +
         (C (repVec P_i 1) : Poly3 K) * (C (B 1 0) * X 0 + C (B 1 1) * X 1 + C (B 1 2) * X 2) +
         (C (repVec P_i 2) : Poly3 K) * (C (B 2 0) * X 0 + C (B 2 1) * X 1 + C (B 2 2) * X 2)
        = C (repVec P_i 0 * B 0 0 + repVec P_i 1 * B 1 0 + repVec P_i 2 * B 2 0) * X 0 +
          C (repVec P_i 0 * B 0 1 + repVec P_i 1 * B 1 1 + repVec P_i 2 * B 2 1) * X 1 +
          C (repVec P_i 0 * B 0 2 + repVec P_i 1 * B 1 2 + repVec P_i 2 * B 2 2) * X 2 := by
            simp only [map_add, map_mul]; ring
      _ = X 0 := by rw [h0, h1, h2]; simp
  -- For any `P_j ≠ P_i`, `killVar 0 (linSubst3 B (linForm (repVec P_j))) ≠ 0`!
  have hlin_other : ∀ P_j ∈ (wordSupp w).erase P_i,
      killVar 0 (linSubst3 B (linForm (repVec P_j))) ≠ 0 := by
    intro P_j hPj h0
    have hne : P_j ≠ P_i := (Finset.mem_erase.mp hPj).1
    -- `killVar 0` kills `X 0`, so coefficients of `X 1` and `X 2` vanish, forcing `repVec P_j = c • repVec P_i`!
    let c0 := repVec P_j 0 * B 0 0 + repVec P_j 1 * B 1 0 + repVec P_j 2 * B 2 0
    let c1 := repVec P_j 0 * B 0 1 + repVec P_j 1 * B 1 1 + repVec P_j 2 * B 2 1
    let c2 := repVec P_j 0 * B 0 2 + repVec P_j 1 * B 1 2 + repVec P_j 2 * B 2 2
    have hexp : linSubst3 B (linForm (repVec P_j)) = C c0 * X 0 + C c1 * X 1 + C c2 * X 2 := by
      simp only [linForm, map_add, map_mul, linSubst3, eval₂Hom_C, eval₂Hom_X', c0, c1, c2]; ring
    rw [hexp] at h0
    have hk : killVar (K := K) (0 : Fin 3) (C c0 * X 0 + C c1 * X 1 + C c2 * X 2) =
        monomial (Finsupp.single 1 1) c1 + monomial (Finsupp.single 2 1) c2 := by
      simp [killVar, show ∀ i : Fin 3, (X i : Poly3 K) = monomial (Finsupp.single i 1) 1 from fun _ => rfl,
        C_mul_monomial]
    rw [hk] at h0
    have hc1 : c1 = 0 := by
      have := congrArg (fun r : Poly3 K => r.coeff (Finsupp.single 1 1)) h0
      simp [coeff_monomial, Finsupp.single_eq_single_iff] at this; exact this
    have hc2 : c2 = 0 := by
      have := congrArg (fun r : Poly3 K => r.coeff (Finsupp.single 2 1)) h0
      simp [coeff_monomial, Finsupp.single_eq_single_iff] at this; exact this
    have hprop : repVec P_j = c0 • repVec P_i := by
      ext k
      have hvec : repVec P_j k = c0 * A 0 k + c1 * A 1 k + c2 * A 2 k := by
        dsimp only [c0, c1, c2]
        fin_cases k
        · change repVec P_j 0 = _ * A 0 0 + _ * A 1 0 + _ * A 2 0
          have h0k := hBA 0 0; have h1k := hBA 1 0; have h2k := hBA 2 0
          simp [matMul3, id3] at h0k h1k h2k
          linear_combination -(repVec P_j 0 * h0k + repVec P_j 1 * h1k + repVec P_j 2 * h2k)
        · change repVec P_j 1 = _ * A 0 1 + _ * A 1 1 + _ * A 2 1
          have h0k := hBA 0 1; have h1k := hBA 1 1; have h2k := hBA 2 1
          simp [matMul3, id3] at h0k h1k h2k
          linear_combination -(repVec P_j 0 * h0k + repVec P_j 1 * h1k + repVec P_j 2 * h2k)
        · change repVec P_j 2 = _ * A 0 2 + _ * A 1 2 + _ * A 2 2
          have h0k := hBA 0 2; have h1k := hBA 1 2; have h2k := hBA 2 2
          simp [matMul3, id3] at h0k h1k h2k
          linear_combination -(repVec P_j 0 * h0k + repVec P_j 1 * h1k + repVec P_j 2 * h2k)
      rw [hvec, hc1, hc2, hrow0 k]; simp [Pi.smul_apply, smul_eq_mul]
    have hc0_ne : c0 ≠ 0 := fun h => repVec_ne_zero P_j (by rw [hprop, h, zero_smul])
    apply hne
    rw [← mkPoint_repVec P_j, ← mkPoint_repVec P_i]
    exact ((mkPoint_eq_iff (repVec_ne_zero P_i) (repVec_ne_zero P_j)).mpr ⟨c0, hc0_ne, hprop⟩).symm
  -- Write `linSubst3 B (wordPoly w) = X 0 ^ (wt P_i) * R` with `killVar 0 R ≠ 0`
  let R : Poly3 K := ∏ P_j ∈ (wordSupp w).erase P_i, (linSubst3 B (linForm (repVec P_j))) ^ intWeight w P_j
  have hP_fact : linSubst3 B (wordPoly w) = X 0 ^ intWeight w P_i * R := by
    rw [wordPoly, ← Finset.mul_prod_erase _ _ hPi, map_mul, map_pow, hlin_i, map_prod]
    congr 1; apply Finset.prod_congr rfl; intro P_j _; rw [map_pow]
  have hR_ne : killVar 0 R ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro P_j hPj
    rw [map_pow]
    exact pow_ne_zero _ (hlin_other P_j hPj)
  -- Compute `pderiv 0 (linSubst3 B (wordPoly w))` two ways!
  have hderiv1 : pderiv 0 (linSubst3 B (wordPoly w)) =
      C (det3 B) * linSubst3 B Q * Mvec K 0 := by
    rw [pderiv0_linSubst3, hQ 0, hQ 1, hQ 2, map_mul, map_mul, map_mul,
      linSubst3_Mvec (p := p) hAB hBA 0, linSubst3_Mvec (p := p) hAB hBA 1,
      linSubst3_Mvec (p := p) hAB hBA 2]
    have h00 := hAB 0 0; have h10 := hAB 1 0; have h20 := hAB 2 0
    simp only [matMul3, id3] at h00 h10 h20
    calc C (B 0 0) * (linSubst3 B Q * (C (det3 B) * (C (A 0 0) * Mvec K 0 + C (A 1 0) * Mvec K 1 + C (A 2 0) * Mvec K 2))) +
         C (B 1 0) * (linSubst3 B Q * (C (det3 B) * (C (A 0 1) * Mvec K 0 + C (A 1 1) * Mvec K 1 + C (A 2 1) * Mvec K 2))) +
         C (B 2 0) * (linSubst3 B Q * (C (det3 B) * (C (A 0 2) * Mvec K 0 + C (A 1 2) * Mvec K 1 + C (A 2 2) * Mvec K 2)))
        = C (det3 B) * linSubst3 B Q *
            (C (A 0 0 * B 0 0 + A 0 1 * B 1 0 + A 0 2 * B 2 0) * Mvec K 0 +
             C (A 1 0 * B 0 0 + A 1 1 * B 1 0 + A 1 2 * B 2 0) * Mvec K 1 +
             C (A 2 0 * B 0 0 + A 2 1 * B 1 0 + A 2 2 * B 2 0) * Mvec K 2) := by
            simp only [map_add, map_mul]; ring
      _ = C (det3 B) * linSubst3 B Q * Mvec K 0 := by rw [h00, h10, h20]; simp
  have hwt_pos : 1 ≤ intWeight w P_i := intWeight_pos_of_mem_supp hPi
  have hderiv2 : pderiv 0 (linSubst3 B (wordPoly w)) =
      X 0 ^ (intWeight w P_i - 1) * (C ((intWeight w P_i : ℕ) : K) * R + X 0 * pderiv 0 R) := by
    rw [hP_fact, pderiv_mul, pderiv_pow, pderiv_X_self, mul_one, ← map_natCast (C (σ := Fin 3))]
    have hpow : (X 0 : Poly3 K) ^ intWeight w P_i = X 0 ^ (intWeight w P_i - 1) * X 0 := by
      conv_lhs => rw [show intWeight w P_i = (intWeight w P_i - 1) + 1 by omega, pow_succ]
    rw [hpow]; ring
  have heq : C (det3 B) * linSubst3 B Q * Mvec K 0 =
      X 0 ^ (intWeight w P_i - 1) * (C ((intWeight w P_i : ℕ) : K) * R + X 0 * pderiv 0 R) :=
    hderiv1.symm.trans hderiv2
  -- Helper: since `killVar 0 (C (det3 B) * Mvec K 0) ≠ 0`, `X 0 ^ r ∣ (C (det3 B) * Mvec K 0) * f → X 0 ^ r ∣ f`!
  have hcancel : ∀ (r : ℕ) (f : Poly3 K), (X 0 : Poly3 K) ^ r ∣ C (det3 B) * f * Mvec K 0 → (X 0 : Poly3 K) ^ r ∣ f := by
    intro r
    induction r with
    | zero => intro f _; simp
    | succ r ih =>
      intro f ⟨g, hg⟩
      have hk0 : killVar 0 (C (det3 B) * f * Mvec K 0) = 0 :=
        (killVar_eq_zero_iff_dvd 0 _).mpr ⟨(X 0 : Poly3 K) ^ r * g, by rw [hg, pow_succ', mul_assoc]⟩
      have hM0_k : killVar (K := K) 0 (Mvec K 0) = Mvec K 0 := by simp [Mvec, killVar]
      rw [map_mul, map_mul, hM0_k] at hk0
      have hC_k : killVar (K := K) (0 : Fin 3) (C (det3 B) : Poly3 K) = C (det3 B) := by simp [killVar]
      rw [hC_k] at hk0
      have hf0 : killVar 0 f = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hk0).resolve_right Mvec_ne_zero.1)).resolve_left (by simpa using hdet)
      obtain ⟨f', hf'⟩ := (killVar_eq_zero_iff_dvd 0 f).mp hf0
      have hstep : (X 0 : Poly3 K) ^ r ∣ C (det3 B) * f' * Mvec K 0 := by
        refine ⟨g, ?_⟩
        apply mul_left_cancel₀ (MvPolynomial.X_ne_zero 0 (R := K))
        calc X 0 * (C (det3 B) * f' * Mvec K 0) = C (det3 B) * (X 0 * f') * Mvec K 0 := by ring
          _ = C (det3 B) * f * Mvec K 0 := by rw [← hf']
          _ = X 0 * (X 0 ^ r * g) := by rw [hg, pow_succ', mul_assoc]
      obtain ⟨q, hq⟩ := ih f' hstep
      exact ⟨q, by rw [hf', hq, pow_succ', mul_assoc]⟩
  refine ⟨hcancel _ _ ⟨_, heq⟩, ?_⟩
  rintro ⟨G, hG⟩
  rw [hG] at heq
  have hpow : (X 0 : Poly3 K) ^ intWeight w P_i = X 0 ^ (intWeight w P_i - 1) * X 0 := by
    conv_lhs => rw [show intWeight w P_i = (intWeight w P_i - 1) + 1 by omega, pow_succ]
  rw [hpow] at heq
  have hlin : C (det3 B) * (X 0 * G) * Mvec K 0 = C ((intWeight w P_i : ℕ) : K) * R + X 0 * pderiv 0 R := by
    apply mul_left_cancel₀ (pow_ne_zero (intWeight w P_i - 1) (MvPolynomial.X_ne_zero 0 (R := K)))
    linear_combination heq
  have hk := congrArg (killVar (K := K) 0) hlin
  have hkX : killVar (K := K) (0 : Fin 3) (X 0) = 0 := by simp [killVar]
  have hkC : ∀ c : K, killVar (K := K) (0 : Fin 3) (C c) = C c := fun c => by simp [killVar]
  simp only [map_mul, map_add, hkX, hkC, zero_mul, mul_zero, add_zero] at hk
  have hwt_ne : ((intWeight w P_i : ℕ) : K) ≠ 0 := by
    intro h0
    have hdvd := (CharP.cast_eq_zero_iff K p _).mp h0
    have hlt := ZMod.val_lt (w P_i)
    have h0' := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  exact hR_ne ((mul_eq_zero.mp hk.symm).resolve_left (by rw [C_eq_zero]; exact hwt_ne))

/-! ### Modulo-`q` Separation Along `X 0 = 0` (`H_r = 0` for `r < w - 1`) -/

/-- Exact `[X 0 ^ r]` coefficient extraction on `Poly3 K`, returning a polynomial in `K[X 1, X 2]`. -/
def coeffX0 (r : ℕ) (f : Poly3 K) : Poly3 K :=
  ∑ m ∈ f.support.filter (fun m => m 0 = r), monomial (m - Finsupp.single 0 r) (f.coeff m)

omit [Fintype K] in
lemma coeff_coeffX0 (r : ℕ) (h : Poly3 K) (u : Fin 3 →₀ ℕ) :
    (coeffX0 r h).coeff u = if u 0 = 0 then h.coeff (u + Finsupp.single 0 r) else 0 := by
  rw [coeffX0, coeff_sum]
  have h1 : ∀ d ∈ h.support.filter (fun d => d 0 = r),
      (monomial (d - Finsupp.single 0 r) (h.coeff d)).coeff u =
        if d = u + Finsupp.single 0 r ∧ u 0 = 0 then h.coeff d else 0 := by
    intro d hd
    have hd0 : d 0 = r := (Finset.mem_filter.mp hd).2
    rw [coeff_monomial]
    have hiff : d - Finsupp.single 0 r = u ↔ d = u + Finsupp.single 0 r ∧ u 0 = 0 := by
      constructor
      · intro heq
        have hu0 : u 0 = 0 := by
          have := congrArg (fun v : Fin 3 →₀ ℕ => v 0) heq; simp [hd0] at this; omega
        refine ⟨?_, hu0⟩
        ext j
        fin_cases j
        · change d 0 = ((u + Finsupp.single (0 : Fin 3) r : Fin 3 →₀ ℕ) 0); simp [hd0, hu0]
        · change d 1 = ((u + Finsupp.single (0 : Fin 3) r : Fin 3 →₀ ℕ) 1)
          have hj := congrArg (fun v : Fin 3 →₀ ℕ => v 1) heq; simp at hj ⊢; omega
        · change d 2 = ((u + Finsupp.single (0 : Fin 3) r : Fin 3 →₀ ℕ) 2)
          have hj := congrArg (fun v : Fin 3 →₀ ℕ => v 2) heq; simp at hj ⊢; omega
      · rintro ⟨rfl, hu0⟩
        ext j; fin_cases j <;> simp
    exact if_congr hiff rfl rfl
  rw [Finset.sum_congr rfl h1]
  by_cases hu0 : u 0 = 0
  · simp only [hu0, and_true, Finset.sum_ite_eq', if_true]
    by_cases hmem : u + Finsupp.single 0 r ∈ h.support
    · rw [if_pos (Finset.mem_filter.mpr ⟨hmem, by simp [hu0]⟩)]
    · rw [if_neg (fun hm => hmem (Finset.mem_filter.mp hm).1)]
      exact (MvPolynomial.notMem_support_iff.mp hmem).symm
  · simp [hu0]

omit [Fintype K] in
lemma coeffX0_X0_pow_mul (r k : ℕ) (g : Poly3 K) (hg0 : g.degreeOf 0 = 0) :
    coeffX0 r (X 0 ^ k * g) = if k = r then g else 0 := by
  ext u
  rw [coeff_coeffX0]
  have hmul_cf : ∀ v : Fin 3 →₀ ℕ, (X 0 ^ k * g).coeff v =
      if k ≤ v 0 then g.coeff (v - Finsupp.single 0 k) else 0 := by
    intro v
    conv_lhs => rw [X_pow_eq_monomial, g.as_sum, Finset.mul_sum, coeff_sum]
    have h1 : ∀ d ∈ g.support, (monomial (Finsupp.single 0 k) 1 * monomial d (g.coeff d)).coeff v =
        if d = v - Finsupp.single 0 k ∧ k ≤ v 0 then g.coeff d else 0 := by
      intro d _
      rw [monomial_mul, one_mul, coeff_monomial]
      have hiff : Finsupp.single 0 k + d = v ↔ d = v - Finsupp.single 0 k ∧ k ≤ v 0 := by
        constructor
        · intro heq
          have h0 := congrArg (fun x : Fin 3 →₀ ℕ => x 0) heq; simp at h0
          refine ⟨?_, by omega⟩
          ext j
          fin_cases j
          · change d 0 = ((v - Finsupp.single (0 : Fin 3) k : Fin 3 →₀ ℕ) 0); simp; omega
          · change d 1 = ((v - Finsupp.single (0 : Fin 3) k : Fin 3 →₀ ℕ) 1)
            have hj := congrArg (fun x : Fin 3 →₀ ℕ => x 1) heq; simp at hj ⊢; omega
          · change d 2 = ((v - Finsupp.single (0 : Fin 3) k : Fin 3 →₀ ℕ) 2)
            have hj := congrArg (fun x : Fin 3 →₀ ℕ => x 2) heq; simp at hj ⊢; omega
        · rintro ⟨rfl, hle⟩
          ext j; fin_cases j
          · simp; omega
          · simp
          · simp
      exact if_congr hiff rfl rfl
    rw [Finset.sum_congr rfl h1]
    by_cases hle : k ≤ v 0
    · simp only [hle, and_true, Finset.sum_ite_eq', if_true]
      by_cases hmem : v - Finsupp.single 0 k ∈ g.support
      · rw [if_pos hmem]
      · rw [if_neg hmem]; exact (MvPolynomial.notMem_support_iff.mp hmem).symm
    · simp [hle]
  by_cases hkr : k = r
  · subst hkr
    rw [if_pos rfl]
    by_cases hu0 : u 0 = 0
    · rw [if_pos hu0, hmul_cf, if_pos (by simp [hu0])]
      have hsub : u + Finsupp.single 0 k - Finsupp.single 0 k = u := by ext j; fin_cases j <;> simp
      rw [hsub]
    · rw [if_neg hu0]
      by_contra hne
      have := MvPolynomial.monomial_le_degreeOf 0 (MvPolynomial.mem_support_iff.mpr (Ne.symm hne))
      omega
  · rw [if_neg hkr, coeff_zero]
    by_cases hu0 : u 0 = 0
    · rw [if_pos hu0, hmul_cf]
      by_cases hle : k ≤ ((u + Finsupp.single (0 : Fin 3) r : Fin 3 →₀ ℕ) 0)
      · rw [if_pos hle]
        have hpos : ((u + Finsupp.single (0 : Fin 3) r - Finsupp.single (0 : Fin 3) k : Fin 3 →₀ ℕ) 0) ≠ 0 := by
          simp [hu0] at hle ⊢; omega
        by_contra hne
        have := MvPolynomial.monomial_le_degreeOf 0 (MvPolynomial.mem_support_iff.mpr hne)
        omega
      · rw [if_neg hle]
    · rw [if_neg hu0]

omit [Fintype K] in
lemma coeffX0_eq_zero_of_X0_pow_dvd {r k : ℕ} {f : Poly3 K}
    (hrk : r < k) (hdvd : (X 0 : Poly3 K) ^ k ∣ f) : coeffX0 r f = 0 := by
  rcases hdvd with ⟨g, rfl⟩
  ext s
  rw [coeff_zero, coeffX0, coeff_sum]
  apply Finset.sum_eq_zero
  intro m hm
  have hm0 : m 0 = r := (Finset.mem_filter.mp hm).2
  have hm_supp : m ∈ (X 0 ^ k * g).support := (Finset.mem_filter.mp hm).1
  exfalso
  have hne := MvPolynomial.mem_support_iff.mp hm_supp
  rw [X_pow_eq_monomial, g.as_sum, Finset.mul_sum, coeff_sum] at hne
  obtain ⟨t, _, htn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [monomial_mul, one_mul, coeff_monomial] at htn
  split_ifs at htn with heq
  · have h0 := congrArg (fun u : Fin 3 →₀ ℕ => u 0) heq
    simp at h0; omega
  · exact absurd rfl htn

omit [Fintype K] in
lemma exists_coeffX0_ne_zero_of_not_dvd {k : ℕ} {f : Poly3 K}
    (hdvd : (X 0 : Poly3 K) ^ k ∣ f) (hndvd : ¬ ((X 0 : Poly3 K) ^ (k + 1) ∣ f)) :
    coeffX0 k f ≠ 0 := by
  intro h0
  apply hndvd
  -- If every `m ∈ f.support` has `m 0 ≥ k` and `coeffX0 k f = 0`, then every `m ∈ f.support` has `m 0 ≥ k + 1`!
  rcases hdvd with ⟨g, rfl⟩
  have hge : ∀ m ∈ ((X 0 : Poly3 K) ^ k * g).support, k + 1 ≤ m 0 := by
    intro m hm
    have hge_k : k ≤ m 0 := by
      have hne := MvPolynomial.mem_support_iff.mp hm
      rw [X_pow_eq_monomial, g.as_sum, Finset.mul_sum, coeff_sum] at hne
      obtain ⟨t, _, htn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [monomial_mul, one_mul, coeff_monomial] at htn
      split_ifs at htn with heq
      · have := congrArg (fun u : Fin 3 →₀ ℕ => u 0) heq; simp at this; omega
      · exact absurd rfl htn
    have hne_k : m 0 ≠ k := by
      intro hm0
      have hc := congrArg (fun p : Poly3 K => p.coeff (m - Finsupp.single 0 k)) h0
      rw [coeff_zero, coeffX0, coeff_sum] at hc
      have hterm : ∀ d ∈ ((X 0 : Poly3 K) ^ k * g).support.filter (fun d => d 0 = k),
          (monomial (d - Finsupp.single 0 k) (((X 0 : Poly3 K) ^ k * g).coeff d)).coeff (m - Finsupp.single 0 k) =
            if d = m then ((X 0 : Poly3 K) ^ k * g).coeff d else 0 := by
        intro d hd
        have hd0 : d 0 = k := (Finset.mem_filter.mp hd).2
        rw [coeff_monomial]
        have hiff : d - Finsupp.single 0 k = m - Finsupp.single 0 k ↔ d = m := by
          constructor
          · intro heq; ext j
            fin_cases j
            · change d 0 = m 0; omega
            · change d 1 = m 1; have hj := congrArg (fun u : Fin 3 →₀ ℕ => u 1) heq; simp at hj; exact hj
            · change d 2 = m 2; have hj := congrArg (fun u : Fin 3 →₀ ℕ => u 2) heq; simp at hj; exact hj
          · rintro rfl; rfl
        exact if_congr hiff rfl rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        if_pos (Finset.mem_filter.mpr ⟨hm, hm0⟩)] at hc
      exact (MvPolynomial.mem_support_iff.mp hm) hc
    omega
  refine ⟨∑ m ∈ ((X 0 : Poly3 K) ^ k * g).support,
    monomial (m - Finsupp.single 0 (k + 1)) (((X 0 : Poly3 K) ^ k * g).coeff m), ?_⟩
  conv_lhs => rw [((X 0 : Poly3 K) ^ k * g).as_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hge1 := hge m hm
  conv_rhs => rw [X_pow_eq_monomial, monomial_mul, one_mul]
  apply congrArg (fun e => monomial e (((X 0 : Poly3 K) ^ k * g).coeff m))
  ext j; fin_cases j <;> (simp; try omega)

omit [Fact p.Prime] [CharP K p] in
/-- **Modulo-`q` Separation Theorem Along `X 0 = 0` (`TwoSigns.md` §3):**
If `L : R6 K` has `Z`-degree `n = p - 2`, `p`-divisible `X`-exponents of degree `D < q`, `q ≥ p²`,
and `Q = evalXZ L` vanishes to exact order `w - 1` along `X 0 = 0` (`1 ≤ w ≤ p - 1`), then:
1. Every monomial `m ∈ (killVar 0 L).support` satisfies `w - 1 ≤ m 4 + m 5` (equivalently `m 3 ≤ n - (w - 1)`).
2. At `r = w - 1`, there exists `m ∈ (killVar 0 L).support` with `m 4 + m 5 = w - 1` (hence `killVar 0 L ≠ 0`)! -/
theorem mod_q_separation_X0 (hp3 : 3 ≤ p) (hq : p * p ≤ Fintype.card K)
    {L : R6 K} {D w : ℕ} (hDq : D < Fintype.card K) (hw1 : 1 ≤ w) (hwp : w ≤ p - 1)
    (hL : ∀ m ∈ L.support, m 3 + m 4 + m 5 = p - 2 ∧
      p ∣ m 0 ∧ p ∣ m 1 ∧ p ∣ m 2 ∧ m 0 + m 1 + m 2 = D)
    (hdvd : (X 0 : Poly3 K) ^ (w - 1) ∣ evalXZ L)
    (hndvd : ¬ ((X 0 : Poly3 K) ^ w ∣ evalXZ L)) :
    (∀ m ∈ (killVar 0 L).support, w - 1 ≤ m 4 + m 5) ∧
    (∃ m ∈ (killVar 0 L).support, m 4 + m 5 = w - 1) := by
  let q := Fintype.card K
  let n := p - 2
  have hq_ge_p : p ≤ q := by nlinarith
  let evalHr (r : ℕ) : Poly3 K :=
    ∑ m ∈ (killVar 0 L).support.filter (fun m => m 4 + m 5 = r),
      monomial (Finsupp.single 1 (m 1 + q * m 5) + Finsupp.single 2 (m 2 + q * m 4))
        ((killVar 0 L).coeff m * (-1 : K) ^ m 4)
  have hcoeff_formula : ∀ r : ℕ, r < p →
      coeffX0 r (evalXZ L) = Mvec K 0 ^ (n - r) * evalHr r := by
    intro r hrp
    let evTrunc : R6 K →+* Poly3 K :=
      MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin 6 =>
        match i with
        | ⟨0, _⟩ => 0
        | ⟨1, _⟩ => X 1
        | ⟨2, _⟩ => X 2
        | ⟨3, _⟩ => Mvec K 0
        | ⟨4, _⟩ => -(X 0 * X 2 ^ q)
        | ⟨5, _⟩ => X 0 * X 1 ^ q
    have hdiff_dvd : (X 0 : Poly3 K) ^ p ∣ evalXZ L - evTrunc (killVar 0 L) := by
      have hstep1 : (X 0 : Poly3 K) ^ p ∣ evalXZ L - evalXZ (killVar 0 L) := by
        have hsub : L - killVar 0 L = ∑ m ∈ L.support.filter (fun m => m 0 ≠ 0), monomial m (L.coeff m) := by
          ext m
          rw [coeff_sub, coeff_killVar, coeff_sum]
          have h1 : ∀ d ∈ L.support.filter (fun d => d 0 ≠ 0),
              (monomial d (L.coeff d)).coeff m = if d = m then L.coeff d else 0 := fun _ _ => by rw [coeff_monomial]
          rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
          by_cases hm0 : m 0 = 0
          · simp [hm0]
          · rw [if_neg hm0, sub_zero]
            by_cases hms : m ∈ L.support
            · rw [if_pos (Finset.mem_filter.mpr ⟨hms, hm0⟩)]
            · rw [if_neg (fun h => hms (Finset.mem_filter.mp h).1)]
              exact MvPolynomial.notMem_support_iff.mp hms
        rw [← map_sub, hsub, map_sum]
        apply Finset.dvd_sum
        intro m hm
        have hms := (Finset.mem_filter.mp hm).1
        have hm0 := (Finset.mem_filter.mp hm).2
        have hge : p ≤ m 0 := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (hL m hms).2.1
        rw [monomial_fin6_eq]
        simp only [map_mul, map_pow, evalXZ, eval₂Hom_C, eval₂Hom_X']
        have hfac : (X 0 : Poly3 K) ^ p ∣ (X 0 : Poly3 K) ^ m 0 := pow_dvd_pow _ hge
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hfac _) _) _) _) _) _
      have hstep2 : (X 0 : Poly3 K) ^ p ∣ evalXZ (killVar 0 L) - evTrunc (killVar 0 L) := by
        have hd4 : (X 0 : Poly3 K) ^ p ∣ Mvec K 1 - (-(X 0 * X 2 ^ q)) := by
          have : Mvec K 1 - (-(X 0 * X 2 ^ q)) = X 2 * X 0 ^ q := by dsimp only [Mvec, q]; ring
          rw [this]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ hq_ge_p) _
        have hd5 : (X 0 : Poly3 K) ^ p ∣ Mvec K 2 - (X 0 * X 1 ^ q) := by
          have : Mvec K 2 - (X 0 * X 1 ^ q) = -(X 1 * X 0 ^ q) := by dsimp only [Mvec, q]; ring
          rw [this]; exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ hq_ge_p) _)
        rw [(killVar 0 L).as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
        apply Finset.dvd_sum
        intro m hm
        have hm0 : m 0 = 0 := by
          by_contra hne
          have := MvPolynomial.mem_support_iff.mp hm
          rw [coeff_killVar, if_neg hne] at this; exact this rfl
        rw [monomial_fin6_eq]
        simp only [map_mul, map_pow, evalXZ, evTrunc, eval₂Hom_C, eval₂Hom_X', hm0, pow_zero, one_mul]
        have hrew : C ((killVar 0 L).coeff m) * (X 1 ^ m 1 * X 2 ^ m 2 * Mvec K 0 ^ m 3 * Mvec K 1 ^ m 4 * Mvec K 2 ^ m 5) -
            C ((killVar 0 L).coeff m) * (X 1 ^ m 1 * X 2 ^ m 2 * Mvec K 0 ^ m 3 * (-(X 0 * X 2 ^ q)) ^ m 4 * (X 0 * X 1 ^ q) ^ m 5) =
            (C ((killVar 0 L).coeff m) * (X 1 ^ m 1 * X 2 ^ m 2 * Mvec K 0 ^ m 3)) *
            ((Mvec K 1 ^ m 4 - (-(X 0 * X 2 ^ q)) ^ m 4) * Mvec K 2 ^ m 5 +
              (-(X 0 * X 2 ^ q)) ^ m 4 * (Mvec K 2 ^ m 5 - (X 0 * X 1 ^ q) ^ m 5)) := by ring
        rw [hrew]
        exact dvd_mul_of_dvd_right (dvd_add
          (dvd_mul_of_dvd_left (dvd_trans hd4 (sub_dvd_pow_sub_pow _ _ _)) _)
          (dvd_mul_of_dvd_right (dvd_trans hd5 (sub_dvd_pow_sub_pow _ _ _)) _)) _
      have htot : evalXZ L - evTrunc (killVar 0 L) =
          (evalXZ L - evalXZ (killVar 0 L)) + (evalXZ (killVar 0 L) - evTrunc (killVar 0 L)) := by ring
      rw [htot]; exact dvd_add hstep1 hstep2
    have hcoeff_eq : coeffX0 r (evalXZ L) = coeffX0 r (evTrunc (killVar 0 L)) := by
      have h0 := coeffX0_eq_zero_of_X0_pow_dvd hrp hdiff_dvd
      ext s
      have hs0 := congrArg (fun f : Poly3 K => f.coeff s) h0
      rw [coeff_zero, coeff_coeffX0, coeff_sub] at hs0
      rw [coeff_coeffX0, coeff_coeffX0]
      split_ifs at hs0 ⊢
      · exact sub_eq_zero.mp hs0
      · rfl
    rw [hcoeff_eq]
    have hcoeff_add_all : ∀ (s : Finset (Fin 6 →₀ ℕ)) (g : (Fin 6 →₀ ℕ) → Poly3 K),
        coeffX0 r (∑ m ∈ s, g m) = ∑ m ∈ s, coeffX0 r (g m) := by
      intro s g; ext u
      rw [coeff_coeffX0, coeff_sum, coeff_sum]
      simp only [coeff_coeffX0]
      split_ifs <;> simp
    rw [(killVar 0 L).as_sum, map_sum, hcoeff_add_all]
    dsimp only [evalHr]
    rw [Finset.mul_sum]
    have hM0_deg0 : (Mvec K 0).degreeOf 0 = 0 := by
      have hX1 : (X 1 : Poly3 K).degreeOf 0 = 0 := by simp [MvPolynomial.degreeOf_X]
      have hX2 : (X 2 : Poly3 K).degreeOf 0 = 0 := by simp [MvPolynomial.degreeOf_X]
      simp only [Mvec, sub_eq_add_neg]
      apply degreeOf_zero_of_add 0
      · exact degreeOf_zero_of_mul 0 hX1 (degreeOf_zero_of_pow 0 _ hX2)
      · exact degreeOf_zero_of_neg 0 (degreeOf_zero_of_mul 0 hX2 (degreeOf_zero_of_pow 0 _ hX1))
    have hterm : ∀ m ∈ (killVar 0 L).support,
        coeffX0 r (evTrunc (monomial m ((killVar 0 L).coeff m))) =
          if m 4 + m 5 = r then
            Mvec K 0 ^ (n - r) *
              monomial (Finsupp.single 1 (m 1 + q * m 5) + Finsupp.single 2 (m 2 + q * m 4))
                ((killVar 0 L).coeff m * (-1 : K) ^ m 4)
          else 0 := by
      intro m hm
      have hm_L : m ∈ L.support ∧ m 0 = 0 := by
        have hne := MvPolynomial.mem_support_iff.mp hm
        rw [coeff_killVar] at hne
        split_ifs at hne with hm0
        · exact ⟨MvPolynomial.mem_support_iff.mpr hne, hm0⟩
        · exact absurd rfl hne
      have hmZ : m 3 + m 4 + m 5 = n := (hL m hm_L.1).1
      have hev_m : evTrunc (monomial m ((killVar 0 L).coeff m)) =
          X 0 ^ (m 4 + m 5) * (Mvec K 0 ^ m 3 *
            monomial (Finsupp.single 1 (m 1 + q * m 5) + Finsupp.single 2 (m 2 + q * m 4))
              ((killVar 0 L).coeff m * (-1 : K) ^ m 4)) := by
        rw [monomial_fin6_eq]
        simp only [map_mul, map_pow, evTrunc, eval₂Hom_C, eval₂Hom_X', hm_L.2, pow_zero, one_mul]
        have hneg : (-(X 0 * X 2 ^ q) : Poly3 K) ^ m 4 =
            C ((-1 : K) ^ m 4) * (X 0 ^ m 4 * X 2 ^ (q * m 4)) := by
          rw [neg_eq_neg_one_mul, mul_pow, mul_pow, ← pow_mul, map_pow, map_neg, map_one]
        rw [hneg, mul_pow, ← pow_mul]
        have hmon : monomial (Finsupp.single (1 : Fin 3) (m 1 + q * m 5) + Finsupp.single 2 (m 2 + q * m 4))
            ((killVar 0 L).coeff m * (-1 : K) ^ m 4) =
            C ((killVar 0 L).coeff m) * C ((-1 : K) ^ m 4) *
              (X 1 ^ m 1 * X 1 ^ (q * m 5) * X 2 ^ m 2 * X 2 ^ (q * m 4)) := by
          simp only [← map_mul, X_pow_eq_monomial, monomial_mul, C_mul_monomial, mul_one]
          apply congrArg (fun e => monomial e ((killVar 0 L).coeff m * (-1 : K) ^ m 4))
          ext j; fin_cases j <;> simp
        rw [hmon, pow_add]; ring
      have hdeg0 : (Mvec K 0 ^ m 3 *
          monomial (Finsupp.single (1 : Fin 3) (m 1 + q * m 5) + Finsupp.single 2 (m 2 + q * m 4))
            ((killVar 0 L).coeff m * (-1 : K) ^ m 4)).degreeOf 0 = 0 := by
        apply degreeOf_zero_of_mul 0 (degreeOf_zero_of_pow 0 _ hM0_deg0)
        apply Nat.eq_zero_of_le_zero
        rw [MvPolynomial.degreeOf_le_iff]
        intro s hs
        have hne := MvPolynomial.mem_support_iff.mp hs
        rw [coeff_monomial] at hne
        by_cases h0 : Finsupp.single (1 : Fin 3) (m 1 + q * m 5) + Finsupp.single 2 (m 2 + q * m 4) = s
        · subst h0; simp
        · rw [if_neg h0] at hne; exact absurd rfl hne
      rw [hev_m, coeffX0_X0_pow_mul _ _ _ hdeg0]
      by_cases hmr : m 4 + m 5 = r
      · rw [if_pos hmr, if_pos hmr, show m 3 = n - r by omega]
      · rw [if_neg hmr, if_neg hmr]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  -- Modulo-`q` injectivity on `evalHr r`: if `evalHr r = 0`, NO `m ∈ (killVar 0 L).support` has `m 4 + m 5 = r`!
  have hmod_q_inj : ∀ r : ℕ, evalHr r = 0 →
      ∀ m ∈ (killVar 0 L).support, m 4 + m 5 ≠ r := by
    intro r h0 m hm hmr
    have hm_L : m ∈ L.support ∧ m 0 = 0 := by
      have hne := MvPolynomial.mem_support_iff.mp hm
      rw [coeff_killVar] at hne
      split_ifs at hne with hm0
      · exact ⟨MvPolynomial.mem_support_iff.mpr hne, hm0⟩
      · exact absurd rfl hne
    have hm_lt : m 1 < q ∧ m 2 < q := by
      have hDsum := (hL m hm_L.1).2.2.2.2; omega
    let target : Fin 3 →₀ ℕ := Finsupp.single 1 (m 1 + q * m 5) + Finsupp.single 2 (m 2 + q * m 4)
    have hc := congrArg (fun f : Poly3 K => f.coeff target) h0
    dsimp only [evalHr] at hc
    rw [coeff_zero, coeff_sum] at hc
    have hterm : ∀ s ∈ (killVar 0 L).support.filter (fun s => s 4 + s 5 = r),
        (monomial (Finsupp.single 1 (s 1 + q * s 5) + Finsupp.single 2 (s 2 + q * s 4))
          ((killVar 0 L).coeff s * (-1 : K) ^ s 4)).coeff target =
          if s = m then (killVar 0 L).coeff s * (-1 : K) ^ s 4 else 0 := by
      intro s hs
      have hs_supp := (Finset.mem_filter.mp hs).1
      have hs_r := (Finset.mem_filter.mp hs).2
      have hs_L : s ∈ L.support ∧ s 0 = 0 := by
        have hne := MvPolynomial.mem_support_iff.mp hs_supp
        rw [coeff_killVar] at hne
        split_ifs at hne with hs0
        · exact ⟨MvPolynomial.mem_support_iff.mpr hne, hs0⟩
        · exact absurd rfl hne
      have hs_lt : s 1 < q ∧ s 2 < q := by
        have hDsum := (hL s hs_L.1).2.2.2.2; omega
      rw [coeff_monomial]
      have hiff : Finsupp.single 1 (s 1 + q * s 5) + Finsupp.single 2 (s 2 + q * s 4) = target ↔ s = m := by
        constructor
        · intro heq
          have h1 := congrArg (fun u : Fin 3 →₀ ℕ => u 1) heq
          have h2 := congrArg (fun u : Fin 3 →₀ ℕ => u 2) heq
          simp [target] at h1 h2
          have hs1 : s 1 = m 1 := by
            have := congrArg (· % q) h1
            rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hs_lt.1, Nat.mod_eq_of_lt hm_lt.1] at this; exact this
          have hs2 : s 2 = m 2 := by
            have := congrArg (· % q) h2
            rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hs_lt.2, Nat.mod_eq_of_lt hm_lt.2] at this; exact this
          have hqpos : 0 < q := Fintype.card_pos
          have hs5 : s 5 = m 5 := Nat.eq_of_mul_eq_mul_left hqpos (by rw [hs1] at h1; omega)
          have hs4 : s 4 = m 4 := Nat.eq_of_mul_eq_mul_left hqpos (by rw [hs2] at h2; omega)
          have hs3 : s 3 = m 3 := by
            have h3s := (hL s hs_L.1).1; have h3m := (hL m hm_L.1).1; omega
          ext i; fin_cases i
          · change s 0 = m 0; rw [hs_L.2, hm_L.2]
          · change s 1 = m 1; exact hs1
          · change s 2 = m 2; exact hs2
          · change s 3 = m 3; exact hs3
          · change s 4 = m 4; exact hs4
          · change s 5 = m 5; exact hs5
        · rintro rfl; rfl
      exact if_congr hiff rfl rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      if_pos (Finset.mem_filter.mpr ⟨hm, hmr⟩)] at hc
    have hsign : (-1 : K) ^ m 4 ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact (MvPolynomial.mem_support_iff.mp hm) ((mul_eq_zero.mp hc).resolve_right hsign)
  -- Conclude both parts!
  refine ⟨?_, ?_⟩
  · intro m hm
    by_contra hlt
    push Not at hlt
    have hcf0 : coeffX0 (m 4 + m 5) (evalXZ L) = 0 :=
      coeffX0_eq_zero_of_X0_pow_dvd hlt hdvd
    rw [hcoeff_formula (m 4 + m 5) (by omega)] at hcf0
    have hHr0 : evalHr (m 4 + m 5) = 0 :=
      (mul_eq_zero.mp hcf0).resolve_left (pow_ne_zero _ Mvec_ne_zero.1)
    exact hmod_q_inj (m 4 + m 5) hHr0 m hm rfl
  · have hcf_ne : coeffX0 (w - 1) (evalXZ L) ≠ 0 :=
      exists_coeffX0_ne_zero_of_not_dvd hdvd (by simpa [Nat.sub_add_cancel hw1] using hndvd)
    rw [hcoeff_formula (w - 1) (by omega)] at hcf_ne
    have hHr_ne : evalHr (w - 1) ≠ 0 := right_ne_zero_of_mul hcf_ne
    by_contra hnone
    push Not at hnone
    have hemp : (killVar 0 L).support.filter (fun m => m 4 + m 5 = w - 1) = ∅ := by
      ext m; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact hnone m
    apply hHr_ne; simp [evalHr, hemp]

/-- Scalar evaluation `evalL L C Z` of `L : R6 K` at `(X, Z) = (C, Z)`. -/
def evalL (L : R6 K) (Cvec Zvec : Vec3 K) : K :=
  MvPolynomial.eval (fun i : Fin 6 =>
    match i with
    | ⟨0, _⟩ => Cvec 0 | ⟨1, _⟩ => Cvec 1 | ⟨2, _⟩ => Cvec 2
    | ⟨3, _⟩ => Zvec 0 | ⟨4, _⟩ => Zvec 1 | ⟨5, _⟩ => Zvec 2) L

omit [Fintype K] in
lemma evalL_linSubst6 {A B : Fin 3 → Fin 3 → K}
    (hBA : ∀ i j : Fin 3, matMul3 B A i j = id3 i j)
    (F : R6 K) (Cvec Zvec : Vec3 K) :
    evalL F Cvec Zvec =
      evalL (linSubst6 B A F)
        (fun i => A i 0 * Cvec 0 + A i 1 * Cvec 1 + A i 2 * Cvec 2)
        (fun i => B 0 i * Zvec 0 + B 1 i * Zvec 1 + B 2 i * Zvec 2) := by
  dsimp only [evalL]
  induction F using MvPolynomial.induction_on with
  | C a => simp [linSubst6]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf]
    congr 1
    fin_cases i
    · simp only [linSubst6, eval₂Hom_X', map_add, map_mul, eval_C, eval_X]
      have h0 := hBA 0 0; have h1 := hBA 0 1; have h2 := hBA 0 2
      simp [matMul3, id3] at h0 h1 h2
      linear_combination -(Cvec 0 * h0 + Cvec 1 * h1 + Cvec 2 * h2)
    · simp only [linSubst6, eval₂Hom_X', map_add, map_mul, eval_C, eval_X]
      have h0 := hBA 1 0; have h1 := hBA 1 1; have h2 := hBA 1 2
      simp [matMul3, id3] at h0 h1 h2
      linear_combination -(Cvec 0 * h0 + Cvec 1 * h1 + Cvec 2 * h2)
    · simp only [linSubst6, eval₂Hom_X', map_add, map_mul, eval_C, eval_X]
      have h0 := hBA 2 0; have h1 := hBA 2 1; have h2 := hBA 2 2
      simp [matMul3, id3] at h0 h1 h2
      linear_combination -(Cvec 0 * h0 + Cvec 1 * h1 + Cvec 2 * h2)
    · simp only [linSubst6, eval₂Hom_X', map_add, map_mul, eval_C, eval_X]
      have h0 := hBA 0 0; have h1 := hBA 1 0; have h2 := hBA 2 0
      simp [matMul3, id3] at h0 h1 h2
      linear_combination -(Zvec 0 * h0 + Zvec 1 * h1 + Zvec 2 * h2)
    · simp only [linSubst6, eval₂Hom_X', map_add, map_mul, eval_C, eval_X]
      have h0 := hBA 0 1; have h1 := hBA 1 1; have h2 := hBA 2 1
      simp [matMul3, id3] at h0 h1 h2
      linear_combination -(Zvec 0 * h0 + Zvec 1 * h1 + Zvec 2 * h2)
    · simp only [linSubst6, eval₂Hom_X', map_add, map_mul, eval_C, eval_X]
      have h0 := hBA 0 2; have h1 := hBA 1 2; have h2 := hBA 2 2
      simp [matMul3, id3] at h0 h1 h2
      linear_combination -(Zvec 0 * h0 + Zvec 1 * h1 + Zvec 2 * h2)

omit [Fintype K] in
lemma evalL_killVar0 (F : R6 K) {Cvec : Vec3 K} (hC0 : Cvec 0 = 0) (Zvec : Vec3 K) :
    evalL F Cvec Zvec = evalL (killVar 0 F) Cvec Zvec := by
  dsimp only [evalL]
  induction F using MvPolynomial.induction_on with
  | C a => simp [killVar]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf]
    congr 1
    fin_cases i <;> simp [killVar, hC0]

/-- Binary crossing substitution `L0(0, u, v; 0, v, -u)` from `R6 K` to `K[u, v]`. -/
def subFiHom : R6 K →+* MvPolynomial (Fin 2) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin 6 =>
    match i with
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => X 0 | ⟨2, _⟩ => X 1
    | ⟨3, _⟩ => 0 | ⟨4, _⟩ => X 1 | ⟨5, _⟩ => -X 0

omit [Fintype K] in
lemma eval_subFiHom (F : R6 K) (u0 v0 : K) :
    MvPolynomial.eval ![u0, v0] (subFiHom F) = evalL F ![0, u0, v0] ![0, v0, -u0] := by
  dsimp only [evalL]
  induction F using MvPolynomial.induction_on with
  | C a => simp [subFiHom]
  | add f g hf hg => simp [hf, hg]
  | mul_X f k hf =>
    rw [map_mul, map_mul, map_mul, hf]; congr 1
    fin_cases k <;> simp [subFiHom]

/-- Univariate Z-shift evaluation `L0(0, u0, v0; 0, v0 + dv*T, -(u0 + du*T))`. -/
def evZHom (u0 v0 du dv : K) : R6 K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C fun i : Fin 6 =>
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => Polynomial.C u0
    | ⟨2, _⟩ => Polynomial.C v0
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => Polynomial.C v0 + Polynomial.C dv * Polynomial.X
    | ⟨5, _⟩ => -(Polynomial.C u0 + Polynomial.C du * Polynomial.X)

omit [Fintype K] in
lemma eval_evZHom (F : R6 K) (u0 v0 du dv t : K) :
    Polynomial.eval t (evZHom u0 v0 du dv F) =
      evalL F ![0, u0, v0] ![0, v0 + dv * t, -(u0 + du * t)] := by
  dsimp only [evalL]
  induction F using MvPolynomial.induction_on with
  | C a => simp [evZHom]
  | add f g hf hg => rw [map_add, map_add, Polynomial.eval_add, hf, hg]
  | mul_X f k hf =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hf]; congr 1
    fin_cases k <;> simp [evZHom]

omit [Fintype K] in
lemma evalL_smul_Z {L : R6 K} {n : ℕ} (hLZ : ∀ m ∈ L.support, m 3 + m 4 + m 5 = n)
    (Cvec Zvec : Vec3 K) (t : K) :
    evalL L Cvec (t • Zvec) = t ^ n * evalL L Cvec Zvec := by
  rw [evalL, evalL, L.as_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hmZ := hLZ m hm
  simp only [eval_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_six,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_six]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  have hpow : t ^ m 3 * t ^ m 4 * t ^ m 5 = t ^ n := by rw [← pow_add, ← pow_add, hmZ]
  linear_combination (L.coeff m * Cvec 0 ^ m 0 * Cvec 1 ^ m 1 * Cvec 2 ^ m 2 *
    Zvec 0 ^ m 3 * Zvec 1 ^ m 4 * Zvec 2 ^ m 5) * hpow

/-- Consequence of `mod_q_separation_X0` for ANY marked point `P_j` and ANY `Cvec ⊥ repVec P_j`:
- if `intWeight w P_j ≥ 2`, then `evalL L Cvec (repVec P_j) = 0`;
- if `intWeight w P_j = p - 1`, then `evalL L Cvec (Z + t • repVec P_j) = evalL L Cvec Z`! -/
lemma evalL_at_marked_line (hp3 : 3 ≤ p) (hq : p * p ≤ Fintype.card K)
    {w : Point2 K → ZMod p} {Q : Poly3 K} {L : R6 K} {D : ℕ} (hDq : D < Fintype.card K)
    (hQ : ∀ j : Fin 3, pderiv j (wordPoly w) = Q * Mvec K j)
    (hL : ∀ m ∈ L.support, m 3 + m 4 + m 5 = p - 2 ∧
      p ∣ m 0 ∧ p ∣ m 1 ∧ p ∣ m 2 ∧ m 0 + m 1 + m 2 = D)
    (hLeval : evalXZ L = Q)
    {P_j : Point2 K} (hPj : P_j ∈ wordSupp w)
    {Cvec : Vec3 K} (hC : dot3 (repVec P_j) Cvec = 0) :
    (2 ≤ intWeight w P_j → evalL L Cvec (repVec P_j) = 0) ∧
    (intWeight w P_j = p - 1 → ∀ (Zvec : Vec3 K) (t : K),
      evalL L Cvec (Zvec + t • repVec P_j) = evalL L Cvec Zvec) := by
  obtain ⟨A, B, hrow0, hAB, hBA, hdet⟩ := exists_gl3_with_row0 (repVec_ne_zero P_j)
  let L' : R6 K := linSubst6 B A L
  have hL'_supp := linSubst6_support_inv (p := p) B A hL
  have hQ'_eq : linSubst3 B Q = C (det3 B ^ (p - 2)) * evalXZ L' := by
    rw [← hLeval]; exact linSubst3_evalXZ_eq (p := p) hAB hBA (fun m hm => (hL m hm).1)
  have ⟨hdvdQ, hndvdQ⟩ := pullback_exact_order_X0 hQ hPj hrow0 hAB hBA hdet
  have hdet_pow : det3 B ^ (p - 2) ≠ 0 := pow_ne_zero _ hdet
  have hdvd : (X 0 : Poly3 K) ^ (intWeight w P_j - 1) ∣ evalXZ L' := by
    rcases hdvdQ with ⟨g, hg⟩
    refine ⟨C ((det3 B ^ (p - 2))⁻¹) * g, ?_⟩
    rw [hQ'_eq] at hg
    have h1 := congrArg (C ((det3 B ^ (p - 2))⁻¹) * ·) hg
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdet_pow, map_one, one_mul] at h1
    rw [h1]; ring
  have hndvd : ¬ ((X 0 : Poly3 K) ^ (intWeight w P_j) ∣ evalXZ L') := by
    rintro ⟨g, hg⟩
    apply hndvdQ
    refine ⟨C (det3 B ^ (p - 2)) * g, ?_⟩
    rw [hQ'_eq, hg]; ring
  have hwt1 : 1 ≤ intWeight w P_j := intWeight_pos_of_mem_supp hPj
  have hwtp : intWeight w P_j ≤ p - 1 := by
    have := ZMod.val_lt (w P_j); unfold intWeight; omega
  have ⟨hsep, _⟩ := mod_q_separation_X0 hp3 hq hDq hwt1 hwtp hL'_supp hdvd hndvd
  -- Relate `evalL L Cvec Zvec = evalL L' (A Cvec) (Bᵀ Zvec)`!
  let AC : Vec3 K := fun i => A i 0 * Cvec 0 + A i 1 * Cvec 1 + A i 2 * Cvec 2
  have hAC0 : AC 0 = 0 := by simp [AC, hrow0]; exact hC
  let BtZ (Zvec : Vec3 K) : Vec3 K := fun i => B 0 i * Zvec 0 + B 1 i * Zvec 1 + B 2 i * Zvec 2
  have heval_pull : ∀ Zvec : Vec3 K, evalL L Cvec Zvec = evalL L' AC (BtZ Zvec) :=
    fun Zvec => evalL_linSubst6 hBA L Cvec Zvec
  have heval_kill : ∀ Z' : Vec3 K, evalL L' AC Z' = evalL (killVar 0 L') AC Z' :=
    fun Z' => evalL_killVar0 L' hAC0 Z'
  have hBt_bi : BtZ (repVec P_j) = ![1, 0, 0] := by
    ext i; fin_cases i
    · have h0i := hAB 0 0; simp [matMul3, id3, hrow0] at h0i; simp [BtZ]; linear_combination h0i
    · have h0i := hAB 0 1; simp [matMul3, id3, hrow0] at h0i; simp [BtZ]; linear_combination h0i
    · have h0i := hAB 0 2; simp [matMul3, id3, hrow0] at h0i; simp [BtZ]; linear_combination h0i
  refine ⟨?_, ?_⟩
  · intro hge2
    rw [heval_pull, heval_kill, hBt_bi, evalL, (killVar 0 L').as_sum, map_sum]
    apply Finset.sum_eq_zero
    intro m hm
    have h45 : 1 ≤ m 4 + m 5 := by have := hsep m hm; omega
    rw [eval_monomial]
    by_cases hm4 : m 4 ≠ 0
    · have hmem : (4 : Fin 6) ∈ m.support := Finsupp.mem_support_iff.mpr hm4
      rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hmem]
      simp [zero_pow hm4]
    · have hm5 : m 5 ≠ 0 := by omega
      have hmem : (5 : Fin 6) ∈ m.support := Finsupp.mem_support_iff.mpr hm5
      rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hmem]
      simp [zero_pow hm5]
  · intro hmax Zvec t
    rw [heval_pull, heval_pull, heval_kill, heval_kill]
    have hBt_add : BtZ (Zvec + t • repVec P_j) = BtZ Zvec + t • ![1, 0, 0] := by
      rw [← hBt_bi]; ext i; simp [BtZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hBt_add, evalL, evalL, (killVar 0 L').as_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hL'm : m ∈ L'.support := by
      have hne := MvPolynomial.mem_support_iff.mp hm
      rw [coeff_killVar] at hne; split_ifs at hne
      · exact MvPolynomial.mem_support_iff.mpr hne
      · exact absurd rfl hne
    have hm3 : m 3 = 0 := by
      have h1 := (hL'_supp m hL'm).1
      have h2 := hsep m hm
      omega
    simp only [eval_monomial]
    congr 1
    apply Finsupp.prod_congr
    intro i hi
    have hi3 : i ≠ 3 := fun h => by subst h; exact Finsupp.mem_support_iff.mp hi hm3
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hi3
    · simp
    · simp

/-! ### Weighted Root Counting for Homogeneous Bivariate Forms -/

/-- Dehomogenize `f(u, v) : MvPolynomial (Fin 2) K` to `f(1, T) : Polynomial K`. -/
def dehomog1 : MvPolynomial (Fin 2) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C fun i : Fin 2 =>
    match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => Polynomial.X

omit [Fintype K] in
/-- **Weighted Projective Root Bound:**
If `f : MvPolynomial (Fin 2) K` is nonzero, homogeneous of degree `N`, and for a finset `S` of
distinct points `P ∈ PG(1, K)` (represented as pairs `(u, v) ≠ (0, 0)` with `u₁ v₂ - v₁ u₂ ≠ 0`)
every point in `S` is a root of multiplicity `≥ k` (`k ≥ 1`), then `k * S.card ≤ N`! -/
lemma bivariate_homog_weighted_root_bound {f : MvPolynomial (Fin 2) K} {N k : ℕ}
    (hf0 : f ≠ 0) (hfhom : ∀ m ∈ f.support, m 0 + m 1 = N) (_hk : 1 ≤ k)
    {ι : Type*} (S : Finset ι) (u v : ι → K)
    (hdist : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → u i * v j - v i * u j ≠ 0)
    (_hnz : ∀ i ∈ S, u i ≠ 0 ∨ v i ≠ 0)
    (hmult_inf : ∀ i ∈ S, u i = 0 → (X 0 : MvPolynomial (Fin 2) K) ^ k ∣ f)
    (hmult_aff : ∀ i ∈ S, u i ≠ 0 →
      (Polynomial.X - Polynomial.C (v i / u i)) ^ k ∣ dehomog1 f) :
    k * S.card ≤ N := by
  let g : Polynomial K := dehomog1 f
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hf0
    ext m
    rw [coeff_zero]
    by_cases hm : m ∈ f.support
    · have hmN := hfhom m hm
      have hc := congrArg (fun r : Polynomial K => r.coeff (m 1)) hg0
      rw [Polynomial.coeff_zero] at hc
      dsimp only [g] at hc
      rw [f.as_sum, map_sum, Polynomial.finsetSum_coeff] at hc
      have hterm : ∀ d ∈ f.support, (dehomog1 (monomial d (f.coeff d))).coeff (m 1) =
          if d = m then f.coeff d else 0 := by
        intro d hd
        have hdN := hfhom d hd
        have hd_eq : dehomog1 (monomial d (f.coeff d)) = Polynomial.C (f.coeff d) * Polynomial.X ^ d 1 := by
          rw [dehomog1, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_two]
          simp
        rw [hd_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hiff : m 1 = d 1 ↔ d = m := by
          constructor
          · intro h1; ext j; fin_cases j
            · change d 0 = m 0; omega
            · change d 1 = m 1; omega
          · rintro rfl; rfl
        by_cases hdm : d = m
        · subst hdm; simp
        · rw [if_neg (fun h => hdm (hiff.mp h)), if_neg hdm, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hm] at hc
      exact hc
    · exact MvPolynomial.notMem_support_iff.mp hm
  have hg_deg : ∀ r : ℕ, (∀ m ∈ f.support, r ≤ m 0) → g.natDegree ≤ N - r := by
    intro r hr
    dsimp only [g]
    rw [f.as_sum, map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    have hmN := hfhom m hm
    have hmr := hr m hm
    have hm_eq : dehomog1 (monomial m (f.coeff m)) = Polynomial.C (f.coeff m) * Polynomial.X ^ m 1 := by
      rw [dehomog1, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      simp
    rw [hm_eq]
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans (by omega))
  -- For any affine subset `T ⊆ S` (`∀ i ∈ T, u i ≠ 0`), `k * T.card ≤ g.natDegree`!
  have haff_bound : ∀ T : Finset ι, T ⊆ S → (∀ i ∈ T, u i ≠ 0) → k * T.card ≤ g.natDegree := by
    intro T hTS huT
    let rootsT : Finset K := T.image (fun i => v i / u i)
    have hinj : Set.InjOn (fun i => v i / u i) T := by
      intro i hi j hj heq
      by_contra hne
      have hd := hdist i (hTS hi) j (hTS hj) hne
      have hui := huT i hi; have huj := huT j hj
      apply hd
      have h1 : (v i / u i) * (u i * u j) = (v j / u j) * (u i * u j) := congrArg (· * (u i * u j)) heq
      field_simp [hui, huj] at h1
      linear_combination -h1
    have hcard_eq : rootsT.card = T.card := Finset.card_image_of_injOn hinj
    have hsub : (rootsT.val.bind (fun a => Multiset.replicate k a)) ≤ g.roots := by
      rw [Multiset.le_iff_count]
      intro a
      by_cases ha : a ∈ rootsT
      · obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp ha
        have hcnt_lhs : Multiset.count (v i / u i) (rootsT.val.bind (fun x => Multiset.replicate k x)) = k := by
          rw [Multiset.count_bind]
          have h1 : (rootsT.val.map (fun x => Multiset.count (v i / u i) (Multiset.replicate k x))).sum =
              ∑ x ∈ rootsT, if v i / u i = x then k else 0 := by
            simp only [Multiset.count_replicate, eq_comm]; rfl
          rw [h1, Finset.sum_ite_eq, if_pos ha]
        rw [hcnt_lhs, Polynomial.count_roots]
        exact (Polynomial.le_rootMultiplicity_iff hg_ne).mpr (hmult_aff i (hTS hiT) (huT i hiT))
      · have hcnt0 : Multiset.count a (rootsT.val.bind (fun x => Multiset.replicate k x)) = 0 := by
          rw [Multiset.count_bind]
          have h1 : (rootsT.val.map (fun x => Multiset.count a (Multiset.replicate k x))).sum =
              ∑ x ∈ rootsT, if a = x then k else 0 := by
            simp only [Multiset.count_replicate, eq_comm]; rfl
          rw [h1, Finset.sum_ite_eq, if_neg ha]
        rw [hcnt0]; exact Nat.zero_le _
    have hcard_le := Multiset.card_le_card hsub
    have hcr := Polynomial.card_roots' g
    have hbind_card : (rootsT.val.bind (fun a => Multiset.replicate k a)).card = k * rootsT.card := by
      rw [Multiset.card_bind]
      simp [mul_comm]
    rw [hbind_card, hcard_eq] at hcard_le
    omega
  by_cases hinf : ∃ i₀ ∈ S, u i₀ = 0
  · obtain ⟨i₀, hi₀S, hui₀⟩ := hinf
    have hdvd := hmult_inf i₀ hi₀S hui₀
    have hk_le_m0 : ∀ m ∈ f.support, k ≤ m 0 := by
      rcases hdvd with ⟨h, rfl⟩
      intro m hm
      have hne := MvPolynomial.mem_support_iff.mp hm
      rw [X_pow_eq_monomial, h.as_sum, Finset.mul_sum, coeff_sum] at hne
      obtain ⟨t, _, htn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [monomial_mul, one_mul, coeff_monomial] at htn
      split_ifs at htn with heq
      · have := congrArg (fun x : Fin 2 →₀ ℕ => x 0) heq; simp at this; omega
      · exact absurd rfl htn
    have hk_le_N : k ≤ N := by
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hf0
      have := hk_le_m0 m hm; have := hfhom m hm; omega
    have haff : ∀ i ∈ S.erase i₀, u i ≠ 0 := by
      intro i hi hui
      have hne := (Finset.mem_erase.mp hi).1
      have hiS := (Finset.mem_erase.mp hi).2
      exact hdist i hiS i₀ hi₀S hne (by rw [hui, hui₀]; ring)
    have h1 := haff_bound (S.erase i₀) (Finset.erase_subset _ _) haff
    have h2 := hg_deg k hk_le_m0
    rw [Finset.card_erase_of_mem hi₀S] at h1
    have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i₀, hi₀S⟩
    have : k * S.card = k * (S.card - 1) + k := by
      rw [← Nat.mul_succ, show (S.card - 1).succ = S.card by omega]
    omega
  · push Not at hinf
    exact (haff_bound S (Finset.Subset.refl S) hinf).trans (by simpa using hg_deg 0 (fun _ _ => Nat.zero_le _))

/-! ### Crossing Count, Scale Averaging (`s = 2`), Multiplicity `≥ p - 2`, and Final Distance Theorem -/

omit [Fintype K] [Fact p.Prime] [CharP K p] in
/-- Helper for `crossing_bounds_at_max_weight`: `subFiHom L0` is nonzero (by `mod_p_residue_separation`)
and homogeneous of degree `D + (p - 2)`! -/
lemma crossing_form_ne_zero_and_homog (hp3 : 3 ≤ p) {L0 : R6 K} {D : ℕ}
    (hL0_inv : ∀ m ∈ L0.support,
      m 0 = 0 ∧ m 3 = 0 ∧ m 4 + m 5 = p - 2 ∧ p ∣ m 1 ∧ p ∣ m 2 ∧ m 1 + m 2 = D)
    {m₀ : Fin 6 →₀ ℕ} (hm₀ : m₀ ∈ L0.support) :
    subFiHom L0 ≠ 0 ∧ ∀ s ∈ (subFiHom L0).support, s 0 + s 1 = D + (p - 2) := by
  let fi : MvPolynomial (Fin 2) K := subFiHom L0
  refine ⟨?_, ?_⟩
  · intro hfi0
    let c : ℕ → MvPolynomial (Fin 2) K := fun j =>
      ∑ m ∈ L0.support.filter (fun m => m 4 = j),
        monomial (Finsupp.single 0 (m 1) + Finsupp.single 1 (m 2)) (L0.coeff m)
    have hsum_eq : ∑ j ∈ Finset.range ((p - 2) + 1),
        c j * (X 1 : MvPolynomial (Fin 2) K) ^ j * (-X 0) ^ ((p - 2) - j) = fi := by
      dsimp only [fi]
      rw [L0.as_sum, map_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : Fin 6 →₀ ℕ => m 4)
        (t := Finset.range ((p - 2) + 1)) (fun m hm => Finset.mem_range.mpr (by have := (hL0_inv m hm).2.2.1; omega))
        (fun m => subFiHom (monomial m (L0.coeff m)))]
      apply Finset.sum_congr rfl
      intro j _
      simp only [c, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m hm
      have hmL0 := (Finset.mem_filter.mp hm).1
      have hm4 := (Finset.mem_filter.mp hm).2
      have ⟨hm0, hm3, hm45, _, _, _⟩ := hL0_inv m hmL0
      have hm5 : m 5 = (p - 2) - j := by omega
      rw [monomial_fin6_eq]
      simp only [map_mul, map_pow, subFiHom, eval₂Hom_C, eval₂Hom_X', hm0, hm3, pow_zero, one_mul, mul_one, hm4, hm5]
      rw [show monomial (Finsupp.single (0 : Fin 2) (m 1) + Finsupp.single 1 (m 2)) (L0.coeff m) =
        C (L0.coeff m) * (X 0 ^ m 1 * X 1 ^ m 2) by
          simp [X_pow_eq_monomial, monomial_mul, C_mul_monomial]]
      ring
    have hsupp_c : ∀ j ≤ p - 2, IsPPowerSupport p (c j) := by
      intro j _ d hd
      have hne := MvPolynomial.mem_support_iff.mp hd
      simp only [c, coeff_sum, coeff_monomial] at hne
      obtain ⟨m, hm, hmn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      split_ifs at hmn with heq
      · subst heq
        have ⟨_, _, _, h1p, h2p, _⟩ := hL0_inv m (Finset.mem_filter.mp hm).1
        exact ⟨by simpa using h1p, by simpa using h2p⟩
      · exact absurd rfl hmn
    have hfi0' : fi = 0 := hfi0
    rw [hfi0'] at hsum_eq
    have hall0 := mod_p_residue_separation (p := p) (n := p - 2) (by omega) c hsupp_c hsum_eq
    have hc_m0 := hall0 (m₀ 4) (by have := (hL0_inv m₀ hm₀).2.2.1; omega)
    have hcoef := congrArg (fun f : MvPolynomial (Fin 2) K =>
      f.coeff (Finsupp.single 0 (m₀ 1) + Finsupp.single 1 (m₀ 2))) hc_m0
    rw [coeff_zero] at hcoef
    simp only [c, coeff_sum, coeff_monomial] at hcoef
    have hterm : ∀ m ∈ L0.support.filter (fun m => m 4 = m₀ 4),
        (if Finsupp.single (0 : Fin 2) (m 1) + Finsupp.single 1 (m 2) =
            Finsupp.single (0 : Fin 2) (m₀ 1) + Finsupp.single 1 (m₀ 2) then L0.coeff m else 0) =
        if m = m₀ then L0.coeff m else 0 := by
      intro m hm
      have hmL0 := (Finset.mem_filter.mp hm).1
      have hm4 := (Finset.mem_filter.mp hm).2
      have h1 := hL0_inv m hmL0; have h2 := hL0_inv m₀ hm₀
      have hiff : Finsupp.single (0 : Fin 2) (m 1) + Finsupp.single 1 (m 2) =
          Finsupp.single (0 : Fin 2) (m₀ 1) + Finsupp.single 1 (m₀ 2) ↔ m = m₀ := by
        constructor
        · intro heq
          have e1 := congrArg (fun u : Fin 2 →₀ ℕ => u 0) heq; simp at e1
          have e2 := congrArg (fun u : Fin 2 →₀ ℕ => u 1) heq; simp at e2
          ext i; fin_cases i
          · change m 0 = m₀ 0; omega
          · change m 1 = m₀ 1; exact e1
          · change m 2 = m₀ 2; exact e2
          · change m 3 = m₀ 3; omega
          · change m 4 = m₀ 4; exact hm4
          · change m 5 = m₀ 5; omega
        · rintro rfl; rfl
      exact if_congr hiff rfl rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      if_pos (Finset.mem_filter.mpr ⟨hm₀, (rfl : m₀ 4 = m₀ 4)⟩)] at hcoef
    exact (MvPolynomial.mem_support_iff.mp hm₀) hcoef
  · intro s hs
    have hne := MvPolynomial.mem_support_iff.mp hs
    rw [L0.as_sum, map_sum, coeff_sum] at hne
    obtain ⟨m, hm, hmn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have ⟨hm0, hm3, hm45, _, _, hmD⟩ := hL0_inv m hm
    rw [monomial_fin6_eq] at hmn
    simp only [map_mul, map_pow, subFiHom, eval₂Hom_C, eval₂Hom_X', hm0, hm3, pow_zero, one_mul, mul_one] at hmn
    have hneg : (-X 0 : MvPolynomial (Fin 2) K) ^ m 5 = C ((-1 : K) ^ m 5) * X 0 ^ m 5 := by
      rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
    rw [hneg] at hmn
    have hmon_eq : C (L0.coeff m) * (X 0 ^ m 1 * X 1 ^ m 2 * X 1 ^ m 4 * (C ((-1 : K) ^ m 5) * X 0 ^ m 5)) =
        monomial (Finsupp.single (0 : Fin 2) (m 1 + m 5) + Finsupp.single 1 (m 2 + m 4))
          (L0.coeff m * (-1 : K) ^ m 5) := by
      simp only [X_pow_eq_monomial, monomial_mul, C_mul_monomial, mul_one, one_mul]
      apply congrArg (fun e => monomial e (L0.coeff m * (-1 : K) ^ m 5))
      ext j; fin_cases j <;> simp
    rw [hmon_eq, coeff_monomial] at hmn
    split_ifs at hmn with heq
    · subst heq; simp; omega
    · exact absurd rfl hmn

/-- Helper for Part 2 of `crossing_bounds_at_max_weight`: if `L0` satisfies the `killVar 0` invariants
and `evalL L0 ![0, u0, v0] ![0, Z1, Z2] = γ * (u0 * Z1 + v0 * Z2)^(p - 2)`, then `(u0 : v0)` is a root
of `subFiHom L0` of multiplicity `≥ p - 2` (both at infinity `u0 = 0` and affinely `u0 ≠ 0`)! -/
lemma crossing_part2_mult (hp3 : 3 ≤ p) (hq : p * p ≤ Fintype.card K)
    {L0 : R6 K} {D : ℕ}
    (hL0_inv : ∀ m ∈ L0.support,
      m 0 = 0 ∧ m 3 = 0 ∧ m 4 + m 5 = p - 2 ∧ p ∣ m 1 ∧ p ∣ m 2 ∧ m 1 + m 2 = D)
    (hfi_hom : ∀ s ∈ (subFiHom L0).support, s 0 + s 1 = D + (p - 2))
    {u0 v0 : K}
    (hform : ∃ γ : K, ∀ Z1 Z2 : K,
      evalL L0 ![0, u0, v0] ![0, Z1, Z2] = γ * (u0 * Z1 + v0 * Z2) ^ (p - 2)) :
    (u0 = 0 → v0 ≠ 0 → (X 0 : MvPolynomial (Fin 2) K) ^ (p - 2) ∣ subFiHom L0) ∧
    (u0 ≠ 0 → (Polynomial.X - Polynomial.C (v0 / u0)) ^ (p - 2) ∣ dehomog1 (subFiHom L0)) := by
  let fi : MvPolynomial (Fin 2) K := subFiHom L0
  have hshift_mod : ∀ (du dv : K) (k : ℕ),
      let evShift : MvPolynomial (Fin 2) K →+* Polynomial K :=
        MvPolynomial.eval₂Hom Polynomial.C fun i : Fin 2 =>
          match i with
          | ⟨0, _⟩ => Polynomial.C u0 + Polynomial.C du * Polynomial.X
          | ⟨1, _⟩ => Polynomial.C v0 + Polynomial.C dv * Polynomial.X
      k < p → (evShift fi).coeff k = (evZHom u0 v0 du dv L0).coeff k := by
    intro du dv k evShift hkp
    have hdvd_p : (Polynomial.X : Polynomial K) ^ p ∣ evShift fi - evZHom u0 v0 du dv L0 := by
      dsimp only [fi]
      rw [L0.as_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro m hm
      have ⟨hm0, hm3, _, h1p, h2p, _⟩ := hL0_inv m hm
      rcases h1p with ⟨k1, hk1⟩; rcases h2p with ⟨k2, hk2⟩
      have hLHS : evShift (subFiHom (monomial m (L0.coeff m))) =
          Polynomial.C (L0.coeff m) *
          ((Polynomial.C u0 + Polynomial.C du * Polynomial.X) ^ p) ^ k1 *
          ((Polynomial.C v0 + Polynomial.C dv * Polynomial.X) ^ p) ^ k2 *
          (Polynomial.C v0 + Polynomial.C dv * Polynomial.X) ^ m 4 *
          (-(Polynomial.C u0 + Polynomial.C du * Polynomial.X)) ^ m 5 := by
        rw [monomial_fin6_eq]
        simp only [map_mul, map_pow, map_neg, subFiHom, evShift, eval₂Hom_C, eval₂Hom_X',
          hm0, hm3, pow_zero, one_mul, mul_one, hk1, hk2, pow_mul]
        ring
      have hRHS : evZHom u0 v0 du dv (monomial m (L0.coeff m)) =
          Polynomial.C (L0.coeff m) *
          (Polynomial.C u0 ^ p) ^ k1 *
          (Polynomial.C v0 ^ p) ^ k2 *
          (Polynomial.C v0 + Polynomial.C dv * Polynomial.X) ^ m 4 *
          (-(Polynomial.C u0 + Polynomial.C du * Polynomial.X)) ^ m 5 := by
        rw [monomial_fin6_eq]
        simp only [map_mul, map_pow, evZHom, eval₂Hom_C, eval₂Hom_X',
          hm0, hm3, pow_zero, one_mul, mul_one, hk1, hk2, pow_mul]
        ring
      rw [hLHS, hRHS]
      have hsub1 : (Polynomial.X : Polynomial K) ^ p ∣
          ((Polynomial.C u0 + Polynomial.C du * Polynomial.X) ^ p) ^ k1 - (Polynomial.C u0 ^ p) ^ k1 := by
        let : CharP (Polynomial K) p := ⟨fun n => by
          rw [← map_natCast Polynomial.C, Polynomial.C_eq_zero]; exact CharP.cast_eq_zero_iff K p n⟩
        apply dvd_trans _ (sub_dvd_pow_sub_pow _ _ k1)
        rw [add_pow_char, mul_pow, add_sub_cancel_left]
        exact dvd_mul_left _ _
      have hsub2 : (Polynomial.X : Polynomial K) ^ p ∣
          ((Polynomial.C v0 + Polynomial.C dv * Polynomial.X) ^ p) ^ k2 - (Polynomial.C v0 ^ p) ^ k2 := by
        let : CharP (Polynomial K) p := ⟨fun n => by
          rw [← map_natCast Polynomial.C, Polynomial.C_eq_zero]; exact CharP.cast_eq_zero_iff K p n⟩
        apply dvd_trans _ (sub_dvd_pow_sub_pow _ _ k2)
        rw [add_pow_char, mul_pow, add_sub_cancel_left]
        exact dvd_mul_left _ _
      have hrew : Polynomial.C (L0.coeff m) * ((Polynomial.C u0 + Polynomial.C du * Polynomial.X) ^ p) ^ k1 *
            ((Polynomial.C v0 + Polynomial.C dv * Polynomial.X) ^ p) ^ k2 *
            (Polynomial.C v0 + Polynomial.C dv * Polynomial.X) ^ m 4 *
            (-(Polynomial.C u0 + Polynomial.C du * Polynomial.X)) ^ m 5 -
          Polynomial.C (L0.coeff m) * (Polynomial.C u0 ^ p) ^ k1 * (Polynomial.C v0 ^ p) ^ k2 *
            (Polynomial.C v0 + Polynomial.C dv * Polynomial.X) ^ m 4 *
            (-(Polynomial.C u0 + Polynomial.C du * Polynomial.X)) ^ m 5 =
          (Polynomial.C (L0.coeff m) * (Polynomial.C v0 + Polynomial.C dv * Polynomial.X) ^ m 4 *
            (-(Polynomial.C u0 + Polynomial.C du * Polynomial.X)) ^ m 5) *
          ((((Polynomial.C u0 + Polynomial.C du * Polynomial.X) ^ p) ^ k1 - (Polynomial.C u0 ^ p) ^ k1) *
            ((Polynomial.C v0 + Polynomial.C dv * Polynomial.X) ^ p) ^ k2 +
           (Polynomial.C u0 ^ p) ^ k1 *
            (((Polynomial.C v0 + Polynomial.C dv * Polynomial.X) ^ p) ^ k2 - (Polynomial.C v0 ^ p) ^ k2)) := by
        ring
      rw [hrew]
      exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hsub1 _) (dvd_mul_of_dvd_right hsub2 _)) _
    rcases hdvd_p with ⟨r, hr⟩
    have hc := congrArg (fun q : Polynomial K => q.coeff k) hr
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul'] at hc
    rw [if_neg (by omega)] at hc
    exact sub_eq_zero.mp hc
  have hevZ_eq : ∀ (du dv : K) (k : ℕ), k < p - 2 →
      (evZHom u0 v0 du dv L0).coeff k = 0 := by
    intro du dv
    obtain ⟨γ, hγ⟩ := hform
    let Rpoly : Polynomial K := evZHom u0 v0 du dv L0 -
      Polynomial.C (γ * (u0 * dv - v0 * du) ^ (p - 2)) * Polynomial.X ^ (p - 2)
    have hdeg_evZ : (evZHom u0 v0 du dv L0).natDegree ≤ p - 2 := by
      rw [L0.as_sum, map_sum]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro m hm
      have ⟨hm0, hm3, hm45, _, _, _⟩ := hL0_inv m hm
      rw [monomial_fin6_eq]
      simp only [map_mul, map_pow, evZHom, eval₂Hom_C, eval₂Hom_X', hm0, hm3, pow_zero, one_mul, mul_one]
      have hlin : ∀ a b : K, (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := fun a b => by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      have h1 : (Polynomial.C (L0.coeff m) * (Polynomial.C u0 ^ m 1 *
          Polynomial.C v0 ^ m 2 *
          (Polynomial.C v0 + Polynomial.C dv * Polynomial.X) ^ m 4 *
          (-(Polynomial.C u0 + Polynomial.C du * Polynomial.X)) ^ m 5)).natDegree ≤
          m 4 + m 5 := by
        have hC : (Polynomial.C (L0.coeff m) * Polynomial.C u0 ^ m 1 *
            Polynomial.C v0 ^ m 2 : Polynomial K) =
            Polynomial.C (L0.coeff m * u0 ^ m 1 * v0 ^ m 2) := by simp
        have hrew : Polynomial.C (L0.coeff m) * (Polynomial.C u0 ^ m 1 *
            Polynomial.C v0 ^ m 2 *
            (Polynomial.C v0 + Polynomial.C dv * Polynomial.X) ^ m 4 *
            (-(Polynomial.C u0 + Polynomial.C du * Polynomial.X)) ^ m 5) =
            Polynomial.C (L0.coeff m * u0 ^ m 1 * v0 ^ m 2) *
            ((Polynomial.C v0 + Polynomial.C dv * Polynomial.X) ^ m 4 *
             (-(Polynomial.C u0 + Polynomial.C du * Polynomial.X)) ^ m 5) := by
          rw [← hC]; ring
        rw [hrew]
        apply (Polynomial.natDegree_C_mul_le _ _).trans
        apply Polynomial.natDegree_mul_le.trans
        have ha : ((Polynomial.C v0 + Polynomial.C dv * Polynomial.X) ^ m 4).natDegree ≤ m 4 :=
          (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (m 4) (hlin v0 dv))
        have hb : ((-(Polynomial.C u0 + Polynomial.C du * Polynomial.X)) ^ m 5).natDegree ≤ m 5 := by
          rw [neg_eq_neg_one_mul, mul_pow, show (-1 : Polynomial K) ^ m 5 = Polynomial.C ((-1 : K) ^ m 5) by simp]
          exact (Polynomial.natDegree_C_mul_le _ _).trans
            ((Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (m 5) (hlin u0 du)))
        omega
      omega
    have hRdeg : Rpoly.natDegree < Fintype.card K := by
      have hle : Rpoly.natDegree ≤ p - 2 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg_evZ
          ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)))
      have : p ≤ Fintype.card K := by nlinarith
      omega
    have hR0 : Rpoly = 0 := by
      by_contra hRne
      have hroots : ∀ t : K, t ∈ Rpoly.roots := by
        intro t
        rw [Polynomial.mem_roots hRne, Polynomial.IsRoot.def]
        have hev_t : Polynomial.eval t (evZHom u0 v0 du dv L0) =
            evalL L0 ![0, u0, v0] ![0, v0 + dv * t, -(u0 + du * t)] :=
          eval_evZHom L0 u0 v0 du dv t
        simp only [Rpoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, hev_t, hγ]
        have hlin_t : u0 * (v0 + dv * t) + v0 * -(u0 + du * t) =
            (u0 * dv - v0 * du) * t := by ring
        rw [hlin_t, mul_pow]; ring
      have hsub : (Finset.univ : Finset K).val ≤ Rpoly.roots := by
        rw [Multiset.le_iff_count]; intro t
        rw [show Multiset.count t (Finset.univ : Finset K).val = 1 by simp]
        exact Nat.succ_le_of_lt (Multiset.count_pos.mpr (hroots t))
      have hcard := Multiset.card_le_card hsub
      have hcr := Polynomial.card_roots' Rpoly
      simp at hcard; omega
    intro k hk
    have hc := congrArg (fun r : Polynomial K => r.coeff k) hR0
    rw [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, if_neg (by omega), mul_zero, sub_zero] at hc
    exact hc
  refine ⟨?_, ?_⟩
  · intro hu0 hv0
    let f2 : Fin 2 → Polynomial K := fun i =>
      match i with | ⟨0, _⟩ => Polynomial.X | ⟨1, _⟩ => Polynomial.C v0
    have hzero : ∀ k < p - 2, (MvPolynomial.eval₂Hom Polynomial.C f2 fi).coeff k = 0 := by
      intro k hk
      have hs := hshift_mod 1 0 k (by omega)
      have hz := hevZ_eq 1 0 k hk
      let f1 : Fin 2 → Polynomial K := fun i =>
        match i with
        | ⟨0, _⟩ => Polynomial.C u0 + Polynomial.C 1 * Polynomial.X
        | ⟨1, _⟩ => Polynomial.C v0 + Polynomial.C 0 * Polynomial.X
      have hf12 : f1 = f2 := by ext i; fin_cases i <;> simp [f1, f2, hu0]
      have heq : MvPolynomial.eval₂Hom Polynomial.C f1 fi = MvPolynomial.eval₂Hom Polynomial.C f2 fi := by
        rw [hf12]
      rw [← heq, hs, hz]
    have hge : ∀ m ∈ fi.support, p - 2 ≤ m 0 := by
      intro m hm
      by_contra hlt; push Not at hlt
      have hc := hzero (m 0) hlt
      rw [fi.as_sum, map_sum, Polynomial.finsetSum_coeff] at hc
      have hterm : ∀ d ∈ fi.support,
          (MvPolynomial.eval₂Hom Polynomial.C f2 (monomial d (fi.coeff d))).coeff (m 0) =
            if d = m then fi.coeff d * v0 ^ d 1 else 0 := by
        intro d hd
        have hdN := hfi_hom d hd; have hmN := hfi_hom m hm
        rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two]
        dsimp only [f2]
        have hmon : Polynomial.C (fi.coeff d) * (Polynomial.X ^ d 0 * Polynomial.C v0 ^ d 1) =
            Polynomial.C (fi.coeff d * v0 ^ d 1) * Polynomial.X ^ d 0 := by simp; ring
        rw [hmon, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hiff : m 0 = d 0 ↔ d = m := by
          constructor
          · intro h0; ext j; fin_cases j
            · change d 0 = m 0; omega
            · change d 1 = m 1; omega
          · rintro rfl; rfl
        by_cases hdm : d = m
        · subst hdm; simp
        · rw [if_neg (fun h => hdm (hiff.mp h)), if_neg hdm, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hm] at hc
      exact (MvPolynomial.mem_support_iff.mp hm) ((mul_eq_zero.mp hc).resolve_right (pow_ne_zero _ hv0))
    refine ⟨∑ m ∈ fi.support, monomial (m - Finsupp.single 0 (p - 2)) (fi.coeff m), ?_⟩
    change fi = _
    conv_lhs => rw [fi.as_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hgem := hge m hm
    conv_rhs => rw [X_pow_eq_monomial, monomial_mul, one_mul]
    apply congrArg (fun e => monomial e (fi.coeff m))
    ext j; fin_cases j <;> (simp; try omega)
  · intro hu_ne
    let evShift : MvPolynomial (Fin 2) K →+* Polynomial K :=
      MvPolynomial.eval₂Hom Polynomial.C fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => Polynomial.C u0 + Polynomial.C 0 * Polynomial.X
        | ⟨1, _⟩ => Polynomial.C v0 + Polynomial.C u0 * Polynomial.X
    have hcomp_eq : evShift fi =
        Polynomial.C (u0 ^ (D + (p - 2))) *
          (dehomog1 fi).comp (Polynomial.X + Polynomial.C (v0 / u0)) := by
      rw [fi.as_sum, map_sum, map_sum, Polynomial.sum_comp, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hmN := hfi_hom m hm
      dsimp only [evShift]
      rw [dehomog1, MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval₂Hom_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp only [map_zero, zero_mul, add_zero, one_pow, one_mul,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
      have hlin : Polynomial.C v0 + Polynomial.C u0 * Polynomial.X =
          Polynomial.C u0 * (Polynomial.X + Polynomial.C (v0 / u0)) := by
        rw [mul_add, ← map_mul, mul_div_cancel₀ _ hu_ne]; ring
      rw [hlin, mul_pow, ← hmN, pow_add, map_mul, map_pow, map_pow]; ring
    have hXpow_dvd : (Polynomial.X : Polynomial K) ^ (p - 2) ∣ evShift fi := by
      rw [Polynomial.X_pow_dvd_iff]
      intro k hk
      rw [hshift_mod 0 u0 k (by omega)]
      exact hevZ_eq 0 u0 k hk
    rw [hcomp_eq] at hXpow_dvd
    rcases hXpow_dvd with ⟨r, hr⟩
    have hcomp_dvd : (Polynomial.X : Polynomial K) ^ (p - 2) ∣
        (dehomog1 fi).comp (Polynomial.X + Polynomial.C (v0 / u0)) := by
      refine ⟨Polynomial.C ((u0 ^ (D + (p - 2)))⁻¹) * r, ?_⟩
      have h1 := congrArg (Polynomial.C ((u0 ^ (D + (p - 2)))⁻¹) * ·) hr
      have hu_pow : u0 ^ (D + (p - 2)) ≠ 0 := pow_ne_zero _ hu_ne
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu_pow, map_one, one_mul] at h1
      rw [h1]; ring
    rcases hcomp_dvd with ⟨s, hs⟩
    refine ⟨s.comp (Polynomial.X - Polynomial.C (v0 / u0)), ?_⟩
    have hback := congrArg (fun q : Polynomial K => q.comp (Polynomial.X - Polynomial.C (v0 / u0))) hs
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      sub_add_cancel, Polynomial.comp_X, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hback
    exact hback

/-- **Main Crossing-Form Lemma (Both `k = 1` for General Scales and `k = p - 2` for Two-Symbol Class `B`):**
Given a dual codeword `w` with `w P₀ = 1`, `0 ≤ D = weightedExcess w < q`, `q ≥ p²`, and a point
`P_i ∈ wordSupp w` with `intWeight w P_i = p - 1`:
1. The number of lines through `P_i` containing at least one other marked point `P_j` of weight `≥ 2` is `≤ D + p - 2`,
   giving `q + 1 ≤ |{P | wt P = 1}| + D + p - 2`.
2. The number `m` of lines through `P_i` containing at least one other marked point `P_j` of weight `p - 1`
   satisfies `(p - 2) * m ≤ D + p - 2`! -/
theorem crossing_bounds_at_max_weight (hp3 : 3 ≤ p) (hq : p * p ≤ Fintype.card K)
    {w : Point2 K → ZMod p} (hw : IsDualCodeword w)
    {P₀ : Point2 K} (hP₀ : w P₀ = 1)
    (hDq : weightedExcess w < (Fintype.card K : ℤ))
    {P_i : Point2 K} (hPi : P_i ∈ wordSupp w) (hPi_max : intWeight w P_i = p - 1) :
    let D := (weightedExcess w).toNat
    let linesPi := Finset.univ.filter (fun L : Line2 K => P_i.1 ≤ L.1)
    let crossGe2 := linesPi.filter (fun L => ∃ P_j ∈ wordSupp w, P_j ≠ P_i ∧ P_j.1 ≤ L.1 ∧ 2 ≤ intWeight w P_j)
    let crossMax := linesPi.filter (fun L => ∃ P_j ∈ wordSupp w, P_j ≠ P_i ∧ P_j.1 ≤ L.1 ∧ intWeight w P_j = p - 1)
    crossGe2.card ≤ D + (p - 2) ∧ (p - 2) * crossMax.card ≤ D + (p - 2) := by
  have ⟨hD0, _⟩ := weightedExcess_nonneg_and_dvd hw hP₀
  let D : ℕ := (weightedExcess w).toNat
  have hDint : (D : ℤ) = weightedExcess w := Int.toNat_of_nonneg hD0
  have hDlt : D < Fintype.card K := by omega
  obtain ⟨Q, L, hQ, hL, hLeval⟩ := codeword_syzygy_and_lift hp3 hq hw hP₀
  obtain ⟨A, B, hrow0, hAB, hBA, hdet⟩ := exists_gl3_with_row0 (repVec_ne_zero P_i)
  let L' : R6 K := linSubst6 B A L
  have hL'_supp := linSubst6_support_inv (p := p) B A hL
  have hQ'_eq : linSubst3 B Q = C (det3 B ^ (p - 2)) * evalXZ L' := by
    rw [← hLeval]; exact linSubst3_evalXZ_eq (p := p) hAB hBA (fun m hm => (hL m hm).1)
  have ⟨hdvdQ, hndvdQ⟩ := pullback_exact_order_X0 hQ hPi hrow0 hAB hBA hdet
  have hdet_pow : det3 B ^ (p - 2) ≠ 0 := pow_ne_zero _ hdet
  have hdvd : (X 0 : Poly3 K) ^ (p - 2) ∣ evalXZ L' := by
    rcases hdvdQ with ⟨g, hg⟩
    rw [hPi_max, show p - 1 - 1 = p - 2 by omega] at hg
    refine ⟨C ((det3 B ^ (p - 2))⁻¹) * g, ?_⟩
    rw [hQ'_eq] at hg
    have h1 := congrArg (C ((det3 B ^ (p - 2))⁻¹) * ·) hg
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdet_pow, map_one, one_mul] at h1
    rw [h1]; ring
  have hndvd : ¬ ((X 0 : Poly3 K) ^ (p - 1) ∣ evalXZ L') := by
    rintro ⟨g, hg⟩; apply hndvdQ
    rw [hPi_max]; exact ⟨C (det3 B ^ (p - 2)) * g, by rw [hQ'_eq, hg]; ring⟩
  have ⟨hsep, ⟨m₀, hm₀, _⟩⟩ := mod_q_separation_X0 hp3 hq hDlt (by omega : 1 ≤ p - 1) (le_refl _) hL'_supp hdvd hndvd
  let L0 : R6 K := killVar 0 L'
  have hL0_ne : L0 ≠ 0 := fun h0 => by dsimp only [L0] at h0; rw [h0] at hm₀; simp at hm₀
  -- Every monomial `m ∈ L0.support` has `m 0 = 0`, `m 3 = 0`, `m 4 + m 5 = p - 2`, `p ∣ m 1`, `p ∣ m 2`, `m 1 + m 2 = D`!
  have hL0_inv : ∀ m ∈ L0.support,
      m 0 = 0 ∧ m 3 = 0 ∧ m 4 + m 5 = p - 2 ∧ p ∣ m 1 ∧ p ∣ m 2 ∧ m 1 + m 2 = D := by
    intro m hm
    have hne := MvPolynomial.mem_support_iff.mp hm
    rw [coeff_killVar] at hne
    split_ifs at hne with hm0
    · have hmL' := MvPolynomial.mem_support_iff.mpr hne
      have ⟨hZ, _, h1p, h2p, hDsum⟩ := hL'_supp m hmL'
      have h45 := hsep m hm
      exact ⟨hm0, by omega, by omega, h1p, h2p, by omega⟩
    · exact absurd rfl hne
  -- Define the binary crossing form `fi : MvPolynomial (Fin 2) K` (`u = X 0`, `v = X 1`): `L0(0, u, v; 0, v, -u)`!
  let fi : MvPolynomial (Fin 2) K := subFiHom L0
  have ⟨hfi_ne, hfi_hom⟩ := crossing_form_ne_zero_and_homog hp3 hL0_inv (show m₀ ∈ L0.support from hm₀)
  -- Coordinate map from lines `L_line` through `P_i` to `(u, v) = ((A * lineNormal L_line) 1, (A * lineNormal L_line) 2)`!
  -- Wait: `P_i ≤ L_line ↔ dot3 (repVec P_i) (lineNormal L_line) = 0 ↔ (A * lineNormal L_line) 0 = 0`!
  let ACof (L_line : Line2 K) : Vec3 K := fun r =>
    A r 0 * lineNormal L_line 0 + A r 1 * lineNormal L_line 1 + A r 2 * lineNormal L_line 2
  let uFn (L_line : Line2 K) : K := ACof L_line 1
  let vFn (L_line : Line2 K) : K := ACof L_line 2
  have hAC0 : ∀ L_line : Line2 K, P_i.1 ≤ L_line.1 → ACof L_line 0 = 0 := by
    intro L_line hPL
    rw [point_le_line_iff, dot3_comm] at hPL
    simp only [ACof, hrow0]; exact hPL
  have hvec_inv : ∀ (L_line : Line2 K) (k : Fin 3),
      lineNormal L_line k = B k 0 * ACof L_line 0 + B k 1 * ACof L_line 1 + B k 2 * ACof L_line 2 := by
    intro L_line k; dsimp only [ACof]; fin_cases k
    · change lineNormal L_line 0 = B 0 0 * _ + B 0 1 * _ + B 0 2 * _
      have hk0 := hBA 0 0; have hk1 := hBA 0 1; have hk2 := hBA 0 2
      simp [matMul3, id3] at hk0 hk1 hk2
      linear_combination -(lineNormal L_line 0 * hk0 + lineNormal L_line 1 * hk1 + lineNormal L_line 2 * hk2)
    · change lineNormal L_line 1 = B 1 0 * _ + B 1 1 * _ + B 1 2 * _
      have hk0 := hBA 1 0; have hk1 := hBA 1 1; have hk2 := hBA 1 2
      simp [matMul3, id3] at hk0 hk1 hk2
      linear_combination -(lineNormal L_line 0 * hk0 + lineNormal L_line 1 * hk1 + lineNormal L_line 2 * hk2)
    · change lineNormal L_line 2 = B 2 0 * _ + B 2 1 * _ + B 2 2 * _
      have hk0 := hBA 2 0; have hk1 := hBA 2 1; have hk2 := hBA 2 2
      simp [matMul3, id3] at hk0 hk1 hk2
      linear_combination -(lineNormal L_line 0 * hk0 + lineNormal L_line 1 * hk1 + lineNormal L_line 2 * hk2)
  have hAC_nz : ∀ L_line : Line2 K, P_i.1 ≤ L_line.1 → uFn L_line ≠ 0 ∨ vFn L_line ≠ 0 := by
    intro L_line hPL
    by_contra hboth; push Not at hboth
    dsimp only [uFn, vFn] at hboth
    have h0 := hAC0 L_line hPL
    apply lineNormal_ne_zero L_line
    ext k
    rw [hvec_inv L_line k, h0, hboth.1, hboth.2]; simp
  have hAC_dist : ∀ L₁ L₂ : Line2 K, P_i.1 ≤ L₁.1 → P_i.1 ≤ L₂.1 → L₁ ≠ L₂ →
      uFn L₁ * vFn L₂ - vFn L₁ * uFn L₂ ≠ 0 := by
    intro L₁ L₂ hP₁ hP₂ hne h0
    have h1_0 := hAC0 L₁ hP₁; have h2_0 := hAC0 L₂ hP₂
    have hcr : cross3 (ACof L₁) (ACof L₂) = 0 := by
      ext r; fin_cases r <;> simp [cross3, h1_0, h2_0, uFn, vFn, h0]
    have hAC1_ne : ACof L₁ ≠ 0 := by
      intro hz; rcases hAC_nz L₁ hP₁ with h | h <;> exact h (congrFun hz _)
    obtain ⟨c, hc⟩ := (cross3_eq_zero_iff hAC1_ne).mp hcr
    have hnorm : lineNormal L₂ = c • lineNormal L₁ := by
      ext k
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hvec_inv L₂ k, hvec_inv L₁ k, hc]; simp [Pi.smul_apply, smul_eq_mul]; ring
    have hc_ne : c ≠ 0 := fun h => lineNormal_ne_zero L₂ (by rw [hnorm, h, zero_smul])
    apply hne
    rw [← mkLine_lineNormal L₁, ← mkLine_lineNormal L₂]
    exact (mkLine_eq_iff (lineNormal_ne_zero L₁) (lineNormal_ne_zero L₂)).mpr ⟨c, hc_ne, hnorm⟩
  -- Pullback relation: `evalL L Cvec Zvec = evalL L0 (A Cvec) (Bᵀ Zvec)` whenever `dot3 (repVec P_i) Cvec = 0`!
  let BtZ (Zvec : Vec3 K) : Vec3 K := fun r => B 0 r * Zvec 0 + B 1 r * Zvec 1 + B 2 r * Zvec 2
  have heval_pull : ∀ (L_line : Line2 K) (hPL : P_i.1 ≤ L_line.1) (Zvec : Vec3 K),
      evalL L (lineNormal L_line) Zvec = evalL L0 (ACof L_line) (BtZ Zvec) := by
    intro L_line hPL Zvec
    rw [evalL_linSubst6 hBA L (lineNormal L_line) Zvec]
    exact evalL_killVar0 L' (hAC0 L_line hPL) (BtZ Zvec)
  -- Evaluate `fi` at `(u, v)` = `evalL L0 ![0, u, v] ![0, v, -u]`!
  have hfi_eval : ∀ u0 v0 : K,
      MvPolynomial.eval ![u0, v0] fi = evalL L0 ![0, u0, v0] ![0, v0, -u0] :=
    fun u0 v0 => eval_subFiHom L0 u0 v0
  -- Also `BtZ (Aᵀ z') = z'` (`BtZ` is left-inverse of `Aᵀ`)!
  let AtZ (Z' : Vec3 K) : Vec3 K := fun r => A 0 r * Z' 0 + A 1 r * Z' 1 + A 2 r * Z' 2
  have hBtAt : ∀ Z' : Vec3 K, BtZ (AtZ Z') = Z' := by
    intro Z'; ext r; fin_cases r
    · have h0r := hAB 0 0; have h1r := hAB 1 0; have h2r := hAB 2 0
      simp [matMul3, id3] at h0r h1r h2r; simp [BtZ, AtZ]
      linear_combination Z' 0 * h0r + Z' 1 * h1r + Z' 2 * h2r
    · have h0r := hAB 0 1; have h1r := hAB 1 1; have h2r := hAB 2 1
      simp [matMul3, id3] at h0r h1r h2r; simp [BtZ, AtZ]
      linear_combination Z' 0 * h0r + Z' 1 * h1r + Z' 2 * h2r
    · have h0r := hAB 0 2; have h1r := hAB 1 2; have h2r := hAB 2 2
      simp [matMul3, id3] at h0r h1r h2r; simp [BtZ, AtZ]
      linear_combination Z' 0 * h0r + Z' 1 * h1r + Z' 2 * h2r
  have hdot_At : ∀ (L_line : Line2 K) (Z' : Vec3 K),
      dot3 (lineNormal L_line) (AtZ Z') = dot3 (ACof L_line) Z' := by
    intro L_line Z'; simp only [dot3, ACof, AtZ]; ring
  -- Helper: any vector `W` orthogonal to `lineNormal L_line` lies in `span {repVec P_i, repVec P_j}` when `P_i ≠ P_j`, both on `L_line`!
  have hspan_perp : ∀ (L_line : Line2 K) (P_j : Point2 K),
      P_i.1 ≤ L_line.1 → P_j.1 ≤ L_line.1 → P_j ≠ P_i →
      ∀ W : Vec3 K, dot3 (lineNormal L_line) W = 0 →
      ∃ α β : K, W = α • repVec P_i + β • repVec P_j := by
    intro L_line P_j hPiL hPjL hne W hW
    have hli : LinearIndependent K ![repVec P_i, repVec P_j] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : g 0 • repVec P_i + g 1 • repVec P_j = 0 := by simpa [Fin.sum_univ_two] using hg
      have hg1 : g 1 = 0 := by
        by_contra h1
        have hrel : repVec P_j = (-(g 0 / g 1)) • repVec P_i := by
          ext r; have hr := congrFun hsum r
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr ⊢
          field_simp [h1]; linear_combination hr
        have hc_ne : -(g 0 / g 1) ≠ 0 := fun h => repVec_ne_zero P_j (by rw [hrel, h, zero_smul])
        apply hne
        rw [← mkPoint_repVec P_j, ← mkPoint_repVec P_i]
        exact ((mkPoint_eq_iff (repVec_ne_zero P_i) (repVec_ne_zero P_j)).mpr ⟨_, hc_ne, hrel⟩).symm
      have hg0 : g 0 = 0 := by
        rw [hg1, zero_smul, add_zero] at hsum
        exact (smul_eq_zero.mp hsum).resolve_right (repVec_ne_zero P_i)
      intro r; fin_cases r <;> assumption
    have hle : Submodule.span K {repVec P_i, repVec P_j} ≤ L_line.1 := by
      rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · have hmem : repVec P_i ∈ (mkPoint (repVec_ne_zero P_i)).1 := Submodule.subset_span (Set.mem_singleton _)
        rw [mkPoint_repVec] at hmem; exact hPiL hmem
      · have hmem : repVec P_j ∈ (mkPoint (repVec_ne_zero P_j)).1 := Submodule.subset_span (Set.mem_singleton _)
        rw [mkPoint_repVec] at hmem; exact hPjL hmem
    have hspan_eq : Submodule.span K {repVec P_i, repVec P_j} = Submodule.span K (Set.range ![repVec P_i, repVec P_j]) := by
      congr 1; ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> (rintro (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr rfl])
    have hfr : Module.finrank K (Submodule.span K {repVec P_i, repVec P_j}) = 2 := by
      rw [hspan_eq, finrank_span_eq_card hli, Fintype.card_fin]
    have hEq : Submodule.span K {repVec P_i, repVec P_j} = L_line.1 :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [hfr, L_line.2])
    have hWmem : W ∈ Submodule.span K {repVec P_i, repVec P_j} := by
      rw [hEq, ← mkLine_lineNormal L_line]; simpa [mkLine, dot3Lin] using hW
    rw [Submodule.mem_span_pair] at hWmem
    obtain ⟨a, b, hab⟩ := hWmem
    exact ⟨a, b, hab.symm⟩
  -- Now prove BOTH parts using `bivariate_homog_weighted_root_bound`!
  dsimp only
  refine ⟨?_, ?_⟩
  · -- Part 1 (`k = 1`): every `L_line ∈ crossGe2` is a root of `fi`!
    have hroot1 : ∀ L_line : Line2 K, P_i.1 ≤ L_line.1 →
        (∃ P_j ∈ wordSupp w, P_j ≠ P_i ∧ P_j.1 ≤ L_line.1 ∧ 2 ≤ intWeight w P_j) →
        MvPolynomial.eval ![uFn L_line, vFn L_line] fi = 0 := by
      intro L_line hPiL ⟨P_j, hPj, hne, hPjL, hge2⟩
      have hACeq : ACof L_line = ![0, uFn L_line, vFn L_line] := by
        ext r; fin_cases r <;> simp [hAC0 L_line hPiL, uFn, vFn]
      let Z' : Vec3 K := ![0, vFn L_line, -uFn L_line]
      let W : Vec3 K := AtZ Z'
      have hW_orth : dot3 (lineNormal L_line) W = 0 := by
        rw [hdot_At, hACeq]; simp [dot3, Z']; ring
      obtain ⟨α, β, hW_span⟩ := hspan_perp L_line P_j hPiL hPjL hne W hW_orth
      have hCi : dot3 (repVec P_i) (lineNormal L_line) = 0 := by
        rw [dot3_comm]; exact (point_le_line_iff P_i L_line).mp hPiL
      have hCj : dot3 (repVec P_j) (lineNormal L_line) = 0 := by
        rw [dot3_comm]; exact (point_le_line_iff P_j L_line).mp hPjL
      have hinv_i := (evalL_at_marked_line hp3 hq hDlt hQ hL hLeval hPi hCi).2 hPi_max
      have hvan_j := (evalL_at_marked_line hp3 hq hDlt hQ hL hLeval hPj hCj).1 hge2
      rw [hfi_eval, ← hACeq]
      change evalL L0 (ACof L_line) Z' = 0
      rw [← hBtAt Z', ← heval_pull L_line hPiL W, hW_span, add_comm,
        hinv_i (β • repVec P_j) α, evalL_smul_Z (fun m hm => (hL m hm).1), hvan_j, mul_zero]
    have h1 := bivariate_homog_weighted_root_bound (f := fi) (N := D + (p - 2)) (k := 1)
      hfi_ne hfi_hom (le_refl 1)
      (Finset.univ.filter (fun L_line : Line2 K => P_i.1 ≤ L_line.1) |>.filter
        (fun L_line => ∃ P_j ∈ wordSupp w, P_j ≠ P_i ∧ P_j.1 ≤ L_line.1 ∧ 2 ≤ intWeight w P_j))
      uFn vFn
      (fun L₁ h₁ L₂ h₂ hne => hAC_dist L₁ L₂
        (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2 hne)
      (fun L₁ h₁ => hAC_nz L₁ (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2)
      (fun L₁ h₁ hu0 => by
        have h0 := hroot1 L₁ (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2 (Finset.mem_filter.mp h₁).2
        rw [hu0] at h0
        have hv0 : vFn L₁ ≠ 0 := (hAC_nz L₁ (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2).resolve_left (not_not.mpr hu0)
        -- For homogeneous `fi` of degree `N`, `eval ![0, v₀] fi = 0` with `v₀ ≠ 0` implies `X 0 ∣ fi`!
        rw [pow_one, ← killVar_eq_zero_iff_dvd]
        ext s; rw [coeff_zero, coeff_killVar]
        split_ifs with hs0
        · by_cases hs : s ∈ fi.support
          · have hs1 : s 1 = D + (p - 2) := by have := hfi_hom s hs; omega
            have hs_eq : s = Finsupp.single 1 (D + (p - 2)) := by ext j; fin_cases j <;> simp [hs0, hs1]
            have hev0 : MvPolynomial.eval ![0, vFn L₁] fi = fi.coeff s * vFn L₁ ^ (D + (p - 2)) := by
              conv_lhs => rw [fi.as_sum, map_sum]
              have hterm : ∀ d ∈ fi.support, MvPolynomial.eval ![0, vFn L₁] (monomial d (fi.coeff d)) =
                  if d = s then fi.coeff d * vFn L₁ ^ (D + (p - 2)) else 0 := by
                intro d hd
                rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
                by_cases hd0 : d 0 = 0
                · have hd1 : d 1 = D + (p - 2) := by have := hfi_hom d hd; omega
                  have hds : d = s := by
                    ext j; fin_cases j
                    · change d 0 = s 0; omega
                    · change d 1 = s 1; omega
                  rw [if_pos hds, hd0, pow_zero, one_mul, hd1]
                · have hds : d ≠ s := fun h => hd0 (by rw [h, hs0])
                  rw [if_neg hds, zero_pow hd0, zero_mul, mul_zero]
              rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hs]
            rw [hev0] at h0
            exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hv0)
          · exact MvPolynomial.notMem_support_iff.mp hs
        · rfl)
      (fun L₁ h₁ hu_ne => by
        have h0 := hroot1 L₁ (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2 (Finset.mem_filter.mp h₁).2
        rw [pow_one, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        -- `eval (v / u) (dehomog1 fi) = u ^ (-N) * eval ![u, v] fi = 0`!
        have hev_dehom : Polynomial.eval (vFn L₁ / uFn L₁) (dehomog1 fi) * uFn L₁ ^ (D + (p - 2)) =
            MvPolynomial.eval ![uFn L₁, vFn L₁] fi := by
          rw [fi.as_sum, map_sum, map_sum, Polynomial.eval_finsetSum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m hm
          have hmN := hfi_hom m hm
          rw [dehomog1, MvPolynomial.eval₂Hom_monomial, eval_monomial,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
          simp only [Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [← hmN, pow_add, div_pow]
          field_simp [hu_ne]
        rw [h0] at hev_dehom
        exact (mul_eq_zero.mp hev_dehom).resolve_right (pow_ne_zero _ hu_ne))
    simpa using h1
  · -- Part 2 (`k = p - 2`): every `L_line ∈ crossMax` has multiplicity `≥ p - 2` in `fi`!
    -- For `L_line ∈ crossMax` with `P_j ≠ P_i` of weight `p - 1`, `evalL L0 ![0, u0, v0] ![0, Z1, Z2] = γ * (u0 * Z1 + v0 * Z2)^(p-2)`!
    have hform_at_C : ∀ L_line : Line2 K, P_i.1 ≤ L_line.1 →
        (∃ P_j ∈ wordSupp w, P_j ≠ P_i ∧ P_j.1 ≤ L_line.1 ∧ intWeight w P_j = p - 1) →
        ∃ γ : K, ∀ Z1 Z2 : K,
          evalL L0 ![0, uFn L_line, vFn L_line] ![0, Z1, Z2] = γ * (uFn L_line * Z1 + vFn L_line * Z2) ^ (p - 2) := by
      intro L_line hPiL ⟨P_j, hPj, hne, hPjL, hPj_max⟩
      have hACeq : ACof L_line = ![0, uFn L_line, vFn L_line] := by
        ext r; fin_cases r <;> simp [hAC0 L_line hPiL, uFn, vFn]
      have hCi : dot3 (repVec P_i) (lineNormal L_line) = 0 := by
        rw [dot3_comm]; exact (point_le_line_iff P_i L_line).mp hPiL
      have hCj : dot3 (repVec P_j) (lineNormal L_line) = 0 := by
        rw [dot3_comm]; exact (point_le_line_iff P_j L_line).mp hPjL
      have hinv_i := (evalL_at_marked_line hp3 hq hDlt hQ hL hLeval hPi hCi).2 hPi_max
      have hinv_j := (evalL_at_marked_line hp3 hq hDlt hQ hL hLeval hPj hCj).2 hPj_max
      -- Pick a vector `w0 : Vec3 K` with `w0 0 = 0` and `u0 * w0 1 + v0 * w0 2 = 1`!
      have hex_w0 : ∃ w0 : Vec3 K, w0 0 = 0 ∧ uFn L_line * w0 1 + vFn L_line * w0 2 = 1 := by
        rcases hAC_nz L_line hPiL with hu | hv
        · exact ⟨![0, (uFn L_line)⁻¹, 0], rfl, by simp [mul_inv_cancel₀ hu]⟩
        · exact ⟨![0, 0, (vFn L_line)⁻¹], rfl, by simp [mul_inv_cancel₀ hv]⟩
      obtain ⟨w0, hw0_0, hw0_dot⟩ := hex_w0
      refine ⟨evalL L0 ![0, uFn L_line, vFn L_line] w0, ?_⟩
      intro Z1 Z2
      let Z' : Vec3 K := ![0, Z1, Z2]
      let lam : K := uFn L_line * Z1 + vFn L_line * Z2
      let diff : Vec3 K := Z' - lam • w0
      have hdiff_orth : dot3 (lineNormal L_line) (AtZ diff) = 0 := by
        rw [hdot_At, hACeq]
        simp only [dot3, diff, Z', lam, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add]
        linear_combination -(uFn L_line * Z1 + vFn L_line * Z2) * hw0_dot
      obtain ⟨α, β, hdiff_span⟩ := hspan_perp L_line P_j hPiL hPjL hne (AtZ diff) hdiff_orth
      have hAt_split : AtZ Z' = lam • AtZ w0 + α • repVec P_i + β • repVec P_j := by
        have hlin : AtZ Z' - lam • AtZ w0 = AtZ diff := by
          ext r; simp only [AtZ, diff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        linear_combination hlin + hdiff_span
      have hstep : evalL L0 ![0, uFn L_line, vFn L_line] Z' =
          evalL L0 ![0, uFn L_line, vFn L_line] (lam • w0) := by
        rw [← hACeq, ← hBtAt Z', ← heval_pull L_line hPiL (AtZ Z'), hAt_split,
          hinv_j _ β, hinv_i _ α]
        have hsmul : AtZ (lam • w0) = lam • AtZ w0 := by
          ext r; simp only [AtZ, Pi.smul_apply, smul_eq_mul]; ring
        rw [← hsmul, heval_pull L_line hPiL, hBtAt]
      rw [hstep, evalL_smul_Z (n := p - 2) (fun m hm => by
        have ⟨_, hm3, hm45, _, _, _⟩ := hL0_inv m hm; omega)]
      ring
    -- Apply `bivariate_homog_weighted_root_bound` with `k = p - 2` via `crossing_part2_mult`!
    refine bivariate_homog_weighted_root_bound (f := fi) (N := D + (p - 2)) (k := p - 2)
      hfi_ne hfi_hom (by omega) _ uFn vFn ?_ ?_ ?_ ?_
    · intro L₁ h₁ L₂ h₂ hne
      exact hAC_dist L₁ L₂
        (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2 hne
    · intro L₁ h₁
      exact hAC_nz L₁ (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
    · intro L₁ h₁ hu0
      exact (crossing_part2_mult hp3 hq hL0_inv hfi_hom
        (hform_at_C L₁ (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2 (Finset.mem_filter.mp h₁).2)).1
        hu0 ((hAC_nz L₁ (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2).resolve_left (not_not.mpr hu0))
    · intro L₁ h₁ hu_ne
      exact (crossing_part2_mult hp3 hq hL0_inv hfi_hom
        (hform_at_C L₁ (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2 (Finset.mem_filter.mp h₁).2)).2
        hu_ne

/-- **Two-Symbol Theorem (Layer 8A):**
For any odd prime power `q = p^e ≥ p^2`, every nonzero dual codeword of weight `d ≤ 2q - (q - p)/(p - 1)`
takes EXACTLY TWO opposite nonzero values in `ZMod p`! -/
theorem plane_dual_two_symbols (hp3 : 3 ≤ p) (hq : p * p ≤ Fintype.card K)
    {w : Point2 K → ZMod p} (hw : IsDualCodeword w) (hne : (wordSupp w).Nonempty)
    (hd : (wordSupp w).card ≤ 2 * Fintype.card K - (Fintype.card K - p) / (p - 1)) :
    (symbolSet w).card = 2 := by
  let q := Fintype.card K
  let h := (q - p) / (p - 1)
  have hrel_nat : (p - 1) * h = q - p := Nat.mul_div_cancel' (card_sub_dvd_and_h (K := K) (p := p)).1
  have hrel : ((p : ℤ) - 1) * (h : ℤ) = (q : ℤ) - (p : ℤ) := by
    have hqp : p ≤ q := by nlinarith
    zify [show 1 ≤ p by omega, hqp] at hrel_nat ⊢; exact hrel_nat
  have hd_int : ((wordSupp w).card : ℤ) ≤ 2 * (q : ℤ) - (h : ℤ) := by
    have hle : h ≤ 2 * q := by
      have : h ≤ q := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
      omega
    change (wordSupp w).card ≤ 2 * q - h at hd
    zify [hle] at hd ⊢; exact hd
  have hd_lt : (wordSupp w).card < 2 * q + 3 := by
    have hsub : 2 * q - h ≤ 2 * q := Nat.sub_le _ _
    change (wordSupp w).card ≤ 2 * q - h at hd
    omega
  -- `symbolSet w` is closed under negation, contains no `0`, and has `≥ 2` elements!
  have hsym_ne0 : ∀ lam ∈ symbolSet w, lam ≠ 0 := by
    intro lam hlam
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hlam
    exact (Finset.mem_filter.mp hP).2
  have hsym_neg : ∀ lam ∈ symbolSet w, -lam ∈ symbolSet w := by
    intro lam hlam
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hlam
    obtain ⟨Q, hQ, _, hQneg⟩ := exists_bisecant_through hw hd_lt hP
    exact Finset.mem_image.mpr ⟨Q, hQ, hQneg⟩
  -- For EVERY `lam ∈ symbolSet w`, let `w_lam P = lam⁻¹ * w P`. Prove `q + 1 ≤ a_1(lam) + D(lam) + p - 2`!
  let wSc (lam : ZMod p) : Point2 K → ZMod p := fun P => lam⁻¹ * w P
  have hscale_bound : ∀ lam ∈ symbolSet w,
      (q : ℤ) + 1 ≤ ((wordSupp w).filter (fun P => w P = lam)).card +
        weightedExcess (wSc lam) + ((p : ℤ) - 2) := by
    intro lam hlam
    have hlam0 : lam ≠ 0 := hsym_ne0 lam hlam
    have hw_lam : IsDualCodeword (wSc lam) := isDualCodeword_smul hw lam⁻¹
    obtain ⟨P₀, hP₀supp, hP₀val⟩ := Finset.mem_image.mp hlam
    have hP₀1 : wSc lam P₀ = 1 := by simp [wSc, hP₀val, inv_mul_cancel₀ hlam0]
    obtain ⟨P_i, hPi_supp, hPi_val⟩ := Finset.mem_image.mp (hsym_neg lam hlam)
    have hPi_neg1 : wSc lam P_i = -1 := by
      simp [wSc, hPi_val, mul_neg, inv_mul_cancel₀ hlam0]
    have hsupp_eq : wordSupp (wSc lam) = wordSupp w := by
      ext P
      simp only [wordSupp, Finset.mem_filter, Finset.mem_univ, true_and, wSc, mul_ne_zero_iff]
      exact and_iff_right (inv_ne_zero hlam0)
    have hPi_supp' : P_i ∈ wordSupp (wSc lam) := hsupp_eq.symm ▸ hPi_supp
    have hPi_max : intWeight (wSc lam) P_i = p - 1 := by
      unfold intWeight; rw [hPi_neg1, ZMod.neg_val', ZMod.val_one p, Nat.mod_eq_of_lt (by omega)]
    -- Show `weightedExcess (wSc lam) < q` via `TwoSignsCore.excess_sum_lt_q`!
    have hw_neg : IsDualCodeword (fun P => -wSc lam P) := by
      convert isDualCodeword_smul hw_lam (-1) using 1
      ext P; simp
    have hD1 := (weightedExcess_nonneg_and_dvd hw_lam hP₀1).1
    have hD2 := (weightedExcess_nonneg_and_dvd hw_neg (by simp [hPi_neg1] : -wSc lam P_i = 1)).1
    have hDsum := weightedExcess_add_neg (wSc lam)
    rw [hsupp_eq] at hDsum
    have hltq := (excess_sum_lt_q (p := (p : ℤ)) (q := (q : ℤ)) (h := (h : ℤ))
      (d := ((wordSupp w).card : ℤ)) (D1 := weightedExcess (wSc lam))
      (D2 := weightedExcess (fun P => -wSc lam P))
      (by omega) (by exact_mod_cast hq) hrel hd_int hDsum).2
    have hDlt : weightedExcess (wSc lam) < (q : ℤ) := by linarith
    have hcross := (crossing_bounds_at_max_weight hp3 hq hw_lam hP₀1 hDlt hPi_supp' hPi_max).1
    -- Every line through `P_i` not in `crossGe2` must contain a point of weight `1` in `wSc lam` (i.e. `w P = lam`)!
    let linesPi := Finset.univ.filter (fun L : Line2 K => P_i.1 ≤ L.1)
    let crossGe2 := linesPi.filter (fun L => ∃ P_j ∈ wordSupp (wSc lam), P_j ≠ P_i ∧ P_j.1 ≤ L.1 ∧ 2 ≤ intWeight (wSc lam) P_j)
    let remLines := linesPi \ crossGe2
    have hrem_card : remLines.card + crossGe2.card = q + 1 := by
      have hsub : crossGe2 ⊆ linesPi := Finset.filter_subset _ _
      rw [Finset.card_sdiff_add_card_eq_card hsub, card_lines_through_point P_i]
    have hrem_has1 : ∀ L ∈ remLines, ∃ P_1 ∈ (wordSupp w).filter (fun P => w P = lam), P_1 ≠ P_i ∧ P_1.1 ≤ L.1 := by
      intro L hL
      have hLlines := (Finset.mem_sdiff.mp hL).1
      have hLnot := (Finset.mem_sdiff.mp hL).2
      have hPiL : P_i.1 ≤ L.1 := (Finset.mem_filter.mp hLlines).2
      -- There must be some `P_1 ∈ wordSupp (wSc lam)` with `P_1 ≠ P_i` and `P_1 ≤ L`
      have hex : ∃ P_1 ∈ wordSupp (wSc lam), P_1 ≠ P_i ∧ P_1.1 ≤ L.1 := by
        by_contra hnone; push Not at hnone
        have hsum := hw_lam L
        rw [Finset.sum_eq_single P_i] at hsum
        · rw [if_pos hPiL] at hsum; exact (Finset.mem_filter.mp hPi_supp').2 hsum
        · intro P _ hne
          by_cases hPL : P.1 ≤ L.1
          · by_cases hPw : wSc lam P = 0
            · simp [hPL, hPw]
            · exact absurd hPL (hnone P (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPw⟩) hne)
          · simp [hPL]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      obtain ⟨P_1, hP1supp, hP1ne, hP1L⟩ := hex
      have hwt1 : intWeight (wSc lam) P_1 = 1 := by
        have hge := intWeight_pos_of_mem_supp hP1supp
        have hlt2 : ¬ (2 ≤ intWeight (wSc lam) P_1) := fun h2 =>
          hLnot (Finset.mem_filter.mpr ⟨hLlines, ⟨P_1, hP1supp, hP1ne, hP1L, h2⟩⟩)
        omega
      have hw1 : w P_1 = lam := by
        have hsc1 : wSc lam P_1 = 1 := by
          have : ((intWeight (wSc lam) P_1 : ℕ) : ZMod p) = wSc lam P_1 := ZMod.natCast_zmod_val _
          rw [hwt1, Nat.cast_one] at this; exact this.symm
        calc w P_1 = lam * (lam⁻¹ * w P_1) := by rw [← mul_assoc, mul_inv_cancel₀ hlam0, one_mul]
          _ = lam * 1 := by rw [← hsc1]
          _ = lam := mul_one _
      exact ⟨P_1, Finset.mem_filter.mpr ⟨hsupp_eq ▸ hP1supp, hw1⟩, hP1ne, hP1L⟩
    choose pick hpick using hrem_has1
    have hrem_le : remLines.card ≤ ((wordSupp w).filter (fun P => w P = lam)).card := by
      have hinj : ∀ L₁ ∈ remLines, ∀ L₂ ∈ remLines,
          (if h1 : L₁ ∈ remLines then pick L₁ h1 else P₀) =
          (if h2 : L₂ ∈ remLines then pick L₂ h2 else P₀) → L₁ = L₂ := by
        intro L₁ h₁ L₂ h₂ heq
        rw [dif_pos h₁, dif_pos h₂] at heq
        have hP1 := hpick L₁ h₁
        have hP2 := hpick L₂ h₂
        rw [← heq] at hP2
        obtain ⟨L₀, _, huniq⟩ := existsUnique_line_through hP1.2.1.symm
        exact (huniq L₁ ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp h₁).1).2, hP1.2.2⟩).trans
          (huniq L₂ ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp h₂).1).2, hP2.2.2⟩).symm
      calc remLines.card
          = (remLines.image (fun L => if h : L ∈ remLines then pick L h else P₀)).card :=
            (Finset.card_image_of_injOn (fun L₁ h₁ L₂ h₂ heq => hinj L₁ h₁ L₂ h₂ heq)).symm
        _ ≤ ((wordSupp w).filter (fun P => w P = lam)).card := by
            apply Finset.card_le_card
            intro P hP
            obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hP
            rw [dif_pos hL]; exact (hpick L hL).1
    have hDint : ((weightedExcess (wSc lam)).toNat : ℤ) = weightedExcess (wSc lam) :=
      Int.toNat_of_nonneg hD1
    have hcross_int : (crossGe2.card : ℤ) ≤ weightedExcess (wSc lam) + ((p : ℤ) - 2) := by
      have hcross' : crossGe2.card ≤ (weightedExcess (wSc lam)).toNat + (p - 2) := hcross
      zify [show 2 ≤ p by omega] at hcross'; linarith
    have hrem_int : (q : ℤ) + 1 ≤ ((wordSupp w).filter (fun P => w P = lam)).card + (crossGe2.card : ℤ) := by
      omega
    linarith
  -- Average over `symbolSet w` and invoke `TwoSignsCore.exclude_ge_four_symbols`!
  let s := (symbolSet w).card
  have hsum_ineq : (s : ℤ) * ((q : ℤ) + 1) ≤
      (∑ lam ∈ symbolSet w, (((wordSupp w).filter (fun P => w P = lam)).card : ℤ)) +
      (∑ lam ∈ symbolSet w, weightedExcess (wSc lam)) +
      (s : ℤ) * ((p : ℤ) - 2) := by
    have h1 := Finset.sum_le_sum hscale_bound
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    dsimp only [s]; linarith
  have hsum_a1 : (∑ lam ∈ symbolSet w, (((wordSupp w).filter (fun P => w P = lam)).card : ℤ)) =
      ((wordSupp w).card : ℤ) := by
    have hnat : ∑ lam ∈ symbolSet w, ((wordSupp w).filter (fun P => w P = lam)).card = (wordSupp w).card :=
      (Finset.card_eq_sum_card_fiberwise (fun P hP => Finset.mem_image_of_mem w hP)).symm
    exact_mod_cast hnat
  have hsum_D : 2 * (∑ lam ∈ symbolSet w, weightedExcess (wSc lam)) =
      (s : ℤ) * ((p : ℤ) * ((wordSupp w).card : ℤ) - 2 * ((p : ℤ) - 1) * (q : ℤ) - 2 * (p : ℤ)) := by
    have hbij : ∑ lam ∈ symbolSet w, weightedExcess (wSc (-lam)) =
        ∑ lam ∈ symbolSet w, weightedExcess (wSc lam) := by
      apply Finset.sum_bij (fun lam _ => -lam)
      · intro lam hlam; exact hsym_neg lam hlam
      · intro _ _ _ _ h; exact neg_inj.mp h
      · intro lam hlam; exact ⟨-lam, hsym_neg lam hlam, neg_neg lam⟩
      · intro _ _; rfl
    have hpair : ∀ lam ∈ symbolSet w,
        weightedExcess (wSc lam) + weightedExcess (wSc (-lam)) =
          (p : ℤ) * ((wordSupp w).card : ℤ) - 2 * ((p : ℤ) - 1) * (q : ℤ) - 2 * (p : ℤ) := by
      intro lam hlam
      have hlam0 := hsym_ne0 lam hlam
      have hneg_eq : wSc (-lam) = fun P => -wSc lam P := by
        ext P; simp [wSc, inv_neg]
      have hsupp_eq : wordSupp (wSc lam) = wordSupp w := by
        ext P
        simp only [wordSupp, Finset.mem_filter, Finset.mem_univ, true_and, wSc, mul_ne_zero_iff]
        exact and_iff_right (inv_ne_zero hlam0)
      rw [hneg_eq, weightedExcess_add_neg, hsupp_eq]
    calc 2 * ∑ lam ∈ symbolSet w, weightedExcess (wSc lam)
        = (∑ lam ∈ symbolSet w, weightedExcess (wSc lam)) +
          (∑ lam ∈ symbolSet w, weightedExcess (wSc (-lam))) := by rw [hbij]; ring
      _ = ∑ lam ∈ symbolSet w, (weightedExcess (wSc lam) + weightedExcess (wSc (-lam))) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ _lam ∈ symbolSet w, ((p : ℤ) * ((wordSupp w).card : ℤ) - 2 * ((p : ℤ) - 1) * (q : ℤ) - 2 * (p : ℤ)) :=
          Finset.sum_congr rfl hpair
      _ = _ := by simp [s]; ring
  have havg : 2 * (s : ℤ) * ((q : ℤ) + 1) ≤
      2 * ((wordSupp w).card : ℤ) +
      (s : ℤ) * ((p : ℤ) * ((wordSupp w).card : ℤ) - 2 * ((p : ℤ) - 1) * (q : ℤ) - 2 * (p : ℤ)) +
      2 * (s : ℤ) * ((p : ℤ) - 2) := by
    rw [hsum_a1] at hsum_ineq; linarith
  have hs_lt4 : s < 4 := by
    by_contra hge4; push Not at hge4
    exact exclude_ge_four_symbols (p := (p : ℤ)) (q := (q : ℤ)) (h := (h : ℤ))
      (d := ((wordSupp w).card : ℤ)) (s := (s : ℤ))
      (by omega) (by exact_mod_cast hq) hrel hd_int (by exact_mod_cast hge4) havg
  -- Also `s` is even and `≥ 2` because `lam ↦ -lam` is a fixed-point-free involution on `symbolSet w`!
  have hs_even : Even s := by
    -- Partition into pairs `{lam, -lam}` or check `card` of subset where `lam.val < p - lam.val`!
    let half := (symbolSet w).filter (fun lam => lam.val < (-lam).val)
    have hdisj : Disjoint half (half.image Neg.neg) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hy).2
      rw [neg_neg] at h1; omega
    have hunion : symbolSet w = half ∪ half.image Neg.neg := by
      ext lam
      simp only [Finset.mem_union, half, Finset.mem_filter, Finset.mem_image]
      constructor
      · intro hlam
        have hlam0 := hsym_ne0 lam hlam
        have hne_val : lam.val ≠ (-lam).val := by
          intro heq
          have h1 : lam = -lam := ZMod.val_injective p heq
          have h2 : (2 : ZMod p) * lam = 0 := by linear_combination h1
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h0
            have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
            have := Nat.le_of_dvd (by norm_num) hdvd; omega
          exact hlam0 ((mul_eq_zero.mp h2).resolve_left h2ne)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · exact Or.inl ⟨hlam, hlt⟩
        · exact Or.inr ⟨-lam, ⟨hsym_neg lam hlam, by simpa using hgt⟩, neg_neg lam⟩
      · rintro (⟨hlam, _⟩ | ⟨y, ⟨hy, _⟩, rfl⟩)
        · exact hlam
        · exact hsym_neg y hy
    have hcard : s = half.card + half.card := by
      dsimp only [s]; rw [hunion, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ neg_injective]
    exact ⟨half.card, hcard⟩
  have hs_pos : 0 < s := by
    obtain ⟨P, hP⟩ := hne
    exact Finset.card_pos.mpr ⟨w P, Finset.mem_image_of_mem w hP⟩
  rcases hs_even with ⟨k, hk⟩
  omega

/-- **HEADLINE THEOREM 1 — Unconditional Odd-Characteristic Plane Dual-Code Minimum Weight Lower Bound:**
For EVERY finite field `K` of odd prime characteristic `p ≥ 3` (`|K| = q = p^e`) and EVERY nonzero
`p`-ary dual codeword `w : Point2 K → ZMod p` of `PG(2, K)`:
$$
(p - 1) \cdot d \ge (2p - 3) \cdot q + p \qquad\text{and}\qquad 2q - \frac{q - p}{p - 1} \le d.
$$ -/
theorem plane_dual_min_weight_lower_bound (hp3 : 3 ≤ p)
    {w : Point2 K → ZMod p} (hw : IsDualCodeword w) (hne : (wordSupp w).Nonempty) :
    (p - 1) * (wordSupp w).card ≥ (2 * p - 3) * Fintype.card K + p ∧
    2 * Fintype.card K - (Fintype.card K - p) / (p - 1) ≤ (wordSupp w).card := by
  let q := Fintype.card K
  let h := (q - p) / (p - 1)
  obtain ⟨e, _, he⟩ := FiniteField.card K p
  have hrel_nat : (p - 1) * h = q - p := Nat.mul_div_cancel' (card_sub_dvd_and_h (K := K) (p := p)).1
  have hqp : p ≤ q := by dsimp only [q]; rw [he]; exact Nat.le_self_pow (PNat.ne_zero e) p
  have hrel : ((p : ℤ) - 1) * (h : ℤ) = (q : ℤ) - (p : ℤ) := by
    zify [show 1 ≤ p by omega, hqp] at hrel_nat ⊢; exact hrel_nat
  have hle_equiv : 2 * q - h ≤ (wordSupp w).card →
      (p - 1) * (wordSupp w).card ≥ (2 * p - 3) * q + p ∧ 2 * q - h ≤ (wordSupp w).card := by
    intro hd_ge
    refine ⟨?_, hd_ge⟩
    have hle : h ≤ 2 * q := ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans (by omega)
    zify [show 1 ≤ p by omega, show 3 ≤ 2 * p by omega, hle] at hd_ge ⊢
    nlinarith [hrel]
  -- Handle `e = 1` (`q = p`) directly via `prime_field_plane_lower_bound`, and `e ≥ 2` (`q ≥ p²`) via §3!
  by_cases he1 : (e : ℕ) = 1
  · have hq_eq : q = p := by dsimp only [q]; rw [he, he1, pow_one]
    have h2p := prime_field_plane_lower_bound hp3 hq_eq hw hne
    apply hle_equiv
    have hh0 : h = 0 := by simp [h, hq_eq]
    omega
  · have hq2 : p * p ≤ q := by
      have he2 : 2 ≤ (e : ℕ) := by have := e.pos; omega
      dsimp only [q]; rw [he, ← sq]
      exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos he2
    by_cases hge : 2 * q - h ≤ (wordSupp w).card
    · exact hle_equiv hge
    · -- Suppose `d < 2q - h`, derive contradiction via `plane_dual_two_symbols` + `crossing_bounds_at_max_weight`!
      push Not at hge
      have hs2 := plane_dual_two_symbols hp3 hq2 hw hne (le_of_lt hge)
      obtain ⟨lam₁, lam₂, hlam_ne, hsym_eq⟩ := Finset.card_eq_two.mp hs2
      have hlam₁_ne0 : lam₁ ≠ 0 := by
        have hmem : lam₁ ∈ symbolSet w := by rw [hsym_eq]; simp
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hmem
        exact (Finset.mem_filter.mp hP).2
      have hlam₂_eq : lam₂ = -lam₁ := by
        have hmem : lam₁ ∈ symbolSet w := by rw [hsym_eq]; simp
        obtain ⟨P, hP, hPl⟩ := Finset.mem_image.mp hmem
        obtain ⟨Q, hQ, _, hQneg⟩ := exists_bisecant_through hw (by
          have hsub : 2 * q - h ≤ 2 * q := Nat.sub_le _ _
          dsimp only [q] at hsub hge; omega) hP
        have hneg_mem : -lam₁ ∈ symbolSet w := Finset.mem_image.mpr ⟨Q, hQ, by rw [hQneg, hPl]⟩
        rw [hsym_eq, Finset.mem_insert, Finset.mem_singleton] at hneg_mem
        rcases hneg_mem with h1 | h2
        · exfalso
          have h2l : (2 : ZMod p) * lam₁ = 0 := by linear_combination -h1
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h0; have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
            have := Nat.le_of_dvd (by norm_num) this; omega
          exact hlam₁_ne0 ((mul_eq_zero.mp h2l).resolve_left h2ne)
        · exact h2.symm
      -- Pick the scale whose `+1` class `A` has size `a ≥ b` (so `D = a + (p - 1)b - (p - 1)q - p < q`)!
      let C1 := (wordSupp w).filter (fun P => w P = lam₁)
      let C2 := (wordSupp w).filter (fun P => w P = -lam₁)
      let lam : ZMod p := if C2.card ≤ C1.card then lam₁ else -lam₁
      have hlam0 : lam ≠ 0 := by dsimp only [lam]; split_ifs <;> [exact hlam₁_ne0; exact neg_ne_zero.mpr hlam₁_ne0]
      let w₁ : Point2 K → ZMod p := fun P => lam⁻¹ * w P
      have hw₁ : IsDualCodeword w₁ := isDualCodeword_smul hw lam⁻¹
      have hsupp1 : wordSupp w₁ = wordSupp w := by
        ext P
        simp only [wordSupp, Finset.mem_filter, Finset.mem_univ, true_and, w₁, mul_ne_zero_iff]
        exact and_iff_right (inv_ne_zero hlam0)
      have hw₁_vals : ∀ P ∈ wordSupp w₁, w₁ P = 1 ∨ w₁ P = -1 := by
        intro P hP
        have hmem : w P ∈ symbolSet w := Finset.mem_image_of_mem w (hsupp1 ▸ hP)
        rw [hsym_eq, hlam₂_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
        dsimp only [w₁, lam]
        split_ifs
        · rcases hmem with h1 | h2
          · exact Or.inl (by rw [h1, inv_mul_cancel₀ hlam₁_ne0])
          · exact Or.inr (by rw [h2, mul_neg, inv_mul_cancel₀ hlam₁_ne0])
        · rcases hmem with h1 | h2
          · exact Or.inr (by rw [h1, inv_neg, neg_mul, inv_mul_cancel₀ hlam₁_ne0])
          · exact Or.inl (by rw [h2, inv_neg, neg_mul, mul_neg, neg_neg, inv_mul_cancel₀ hlam₁_ne0])
      let Aset := (wordSupp w₁).filter (fun P => w₁ P = 1)
      let Bset := (wordSupp w₁).filter (fun P => w₁ P = -1)
      have hAB_disj : Disjoint Aset Bset := by
        rw [Finset.disjoint_left]; intro P hA hB
        have h1 := (Finset.mem_filter.mp hA).2; have h2 := (Finset.mem_filter.mp hB).2
        have h20 : (2 : ZMod p) = 0 := by linear_combination h2 - h1
        have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
        have := Nat.le_of_dvd (by norm_num) hdvd; omega
      have hAB_union : Aset ∪ Bset = wordSupp w₁ := by
        ext P; simp only [Finset.mem_union, Aset, Bset, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun hP => (hw₁_vals P hP).elim (fun h1 => Or.inl ⟨hP, h1⟩) (fun h2 => Or.inr ⟨hP, h2⟩)⟩
      have hab_sum : (Aset.card : ℤ) + (Bset.card : ℤ) = ((wordSupp w).card : ℤ) := by
        have : Aset.card + Bset.card = (wordSupp w).card := by
          rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, hsupp1]
        exact_mod_cast this
      have hA_ne : Aset.Nonempty := by
        have hmem : lam ∈ symbolSet w := by
          rw [hsym_eq, hlam₂_eq]; dsimp only [lam]; split_ifs <;> simp
        obtain ⟨P, hP, hPl⟩ := Finset.mem_image.mp hmem
        exact ⟨P, Finset.mem_filter.mpr ⟨hsupp1.symm ▸ hP, by simp [w₁, hPl, inv_mul_cancel₀ hlam0]⟩⟩
      have hB_ne : Bset.Nonempty := by
        have hmem : -lam ∈ symbolSet w := by
          rw [hsym_eq, hlam₂_eq]; dsimp only [lam]; split_ifs <;> simp
        obtain ⟨P, hP, hPl⟩ := Finset.mem_image.mp hmem
        exact ⟨P, Finset.mem_filter.mpr ⟨hsupp1.symm ▸ hP, by simp [w₁, hPl, mul_neg, inv_mul_cancel₀ hlam0]⟩⟩
      obtain ⟨P₀, hP₀A⟩ := hA_ne
      obtain ⟨P_i, hPiB⟩ := hB_ne
      have hP₀1 : w₁ P₀ = 1 := (Finset.mem_filter.mp hP₀A).2
      have hPi_supp : P_i ∈ wordSupp w₁ := (Finset.mem_filter.mp hPiB).1
      have hPi_neg1 : w₁ P_i = -1 := (Finset.mem_filter.mp hPiB).2
      have hPi_max : intWeight w₁ P_i = p - 1 := by
        unfold intWeight; rw [hPi_neg1, ZMod.neg_val', ZMod.val_one p, Nat.mod_eq_of_lt (by omega)]
      -- Compute `D = a + (p - 1)b - (p - 1)q - p` and `0 ≤ D < q`!
      have hD_formula : weightedExcess w₁ =
          (Aset.card : ℤ) + ((p : ℤ) - 1) * (Bset.card : ℤ) - ((p : ℤ) - 1) * (q : ℤ) - (p : ℤ) := by
        unfold weightedExcess
        rw [← hAB_union, Finset.sum_union hAB_disj]
        have hAsum : ∑ P ∈ Aset, (intWeight w₁ P : ℤ) = (Aset.card : ℤ) := by
          have : ∀ P ∈ Aset, (intWeight w₁ P : ℤ) = 1 := fun P hP => by
            unfold intWeight; rw [(Finset.mem_filter.mp hP).2, ZMod.val_one p]; norm_num
          rw [Finset.sum_congr rfl this]; simp
        have hBsum : ∑ P ∈ Bset, (intWeight w₁ P : ℤ) = ((p : ℤ) - 1) * (Bset.card : ℤ) := by
          have : ∀ P ∈ Bset, (intWeight w₁ P : ℤ) = (p : ℤ) - 1 := fun P hP => by
            unfold intWeight; rw [(Finset.mem_filter.mp hP).2, ZMod.neg_val', ZMod.val_one p,
              Nat.mod_eq_of_lt (by omega), Nat.cast_sub (by omega), Nat.cast_one]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hAsum, hBsum]
      have hw₁_neg : IsDualCodeword (fun P => -w₁ P) := by
        convert isDualCodeword_smul hw₁ (-1) using 1
        ext P; simp
      have hD1 := (weightedExcess_nonneg_and_dvd hw₁ hP₀1).1
      have hD2 := (weightedExcess_nonneg_and_dvd hw₁_neg (by simp [hPi_neg1] : -w₁ P_i = 1)).1
      have hDsum := weightedExcess_add_neg w₁
      rw [hsupp1] at hDsum
      have hd_int : ((wordSupp w).card : ℤ) ≤ 2 * (q : ℤ) - (h : ℤ) := by
        have hle : h ≤ 2 * q := ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans (by omega)
        zify [hle] at hge; omega
      have hDlt : weightedExcess w₁ < (q : ℤ) := by
        have := (excess_sum_lt_q (p := (p : ℤ)) (q := (q : ℤ)) (h := (h : ℤ))
          (d := ((wordSupp w).card : ℤ)) (D1 := weightedExcess w₁)
          (D2 := weightedExcess (fun P => -w₁ P))
          (by omega) (by exact_mod_cast hq2) hrel hd_int hDsum).2
        linarith
      -- Apply `crossing_bounds_at_max_weight` Part 2!
      have hcrossMax := (crossing_bounds_at_max_weight hp3 hq2 hw₁ hP₀1 hDlt hPi_supp hPi_max).2
      let linesPi := Finset.univ.filter (fun L : Line2 K => P_i.1 ≤ L.1)
      let crossMax := linesPi.filter (fun L => ∃ P_j ∈ wordSupp w₁, P_j ≠ P_i ∧ P_j.1 ≤ L.1 ∧ intWeight w₁ P_j = p - 1)
      let remLines := linesPi \ crossMax
      have hrem_card : remLines.card + crossMax.card = q + 1 := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _), card_lines_through_point P_i]
      have hrem_hasA : ∀ L ∈ remLines, ∃ P_1 ∈ Aset, P_1 ≠ P_i ∧ P_1.1 ≤ L.1 := by
        intro L hL
        have hLlines := (Finset.mem_sdiff.mp hL).1
        have hLnot := (Finset.mem_sdiff.mp hL).2
        have hPiL := (Finset.mem_filter.mp hLlines).2
        have hex : ∃ P_1 ∈ wordSupp w₁, P_1 ≠ P_i ∧ P_1.1 ≤ L.1 := by
          by_contra hnone; push Not at hnone
          have hsum := hw₁ L
          rw [Finset.sum_eq_single P_i] at hsum
          · rw [if_pos hPiL] at hsum; exact (Finset.mem_filter.mp hPi_supp).2 hsum
          · intro P _ hne
            by_cases hPL : P.1 ≤ L.1
            · by_cases hPw : w₁ P = 0
              · simp [hPL, hPw]
              · exact absurd hPL (hnone P (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPw⟩) hne)
            · simp [hPL]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        obtain ⟨P_1, hP1supp, hP1ne, hP1L⟩ := hex
        rcases hw₁_vals P_1 hP1supp with h1 | hneg1
        · exact ⟨P_1, Finset.mem_filter.mpr ⟨hP1supp, h1⟩, hP1ne, hP1L⟩
        · exfalso
          have hmax1 : intWeight w₁ P_1 = p - 1 := by
            unfold intWeight; rw [hneg1, ZMod.neg_val', ZMod.val_one p, Nat.mod_eq_of_lt (by omega)]
          exact hLnot (Finset.mem_filter.mpr ⟨hLlines, ⟨P_1, hP1supp, hP1ne, hP1L, hmax1⟩⟩)
      choose pickA hpickA using hrem_hasA
      have hrem_le : remLines.card ≤ Aset.card := by
        have hinj : Set.InjOn (fun L => if h : L ∈ remLines then pickA L h else P₀) remLines := by
          intro L₁ h₁ L₂ h₂ heq
          dsimp only at heq
          rw [dif_pos (Finset.mem_coe.mp h₁), dif_pos (Finset.mem_coe.mp h₂)] at heq
          have h1 := hpickA L₁ h₁; have h2 := hpickA L₂ h₂; rw [← heq] at h2
          obtain ⟨L₀, _, huniq⟩ := existsUnique_line_through h1.2.1.symm
          exact (huniq L₁ ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp h₁).1).2, h1.2.2⟩).trans
            (huniq L₂ ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp h₂).1).2, h2.2.2⟩).symm
        calc remLines.card
            = (remLines.image (fun L => if h : L ∈ remLines then pickA L h else P₀)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ Aset.card := Finset.card_le_card (fun P hP => by
              obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hP
              rw [dif_pos hL]; exact (hpickA L hL).1)
      have hDint : ((weightedExcess w₁).toNat : ℤ) = weightedExcess w₁ := Int.toNat_of_nonneg hD1
      have hlow : (q : ℤ) + 1 - (Aset.card : ℤ) ≤ (crossMax.card : ℤ) := by omega
      have hhigh : ((p : ℤ) - 2) * (crossMax.card : ℤ) ≤ weightedExcess w₁ + ((p : ℤ) - 2) := by
        have hcrossMax' : (p - 2) * crossMax.card ≤ (weightedExcess w₁).toNat + (p - 2) := hcrossMax
        zify [show 2 ≤ p by omega] at hcrossMax'; linarith
      have hbound := (plane_lower_bound (p := (p : ℤ)) (q := (q : ℤ)) (h := (h : ℤ))
        (d := ((wordSupp w).card : ℤ)) (a := (Aset.card : ℤ)) (b := (Bset.card : ℤ))
        (D := weightedExcess w₁) (m := (crossMax.card : ℤ))
        (by omega) hrel hab_sum hD_formula hlow hhigh).2
      have hle : h ≤ 2 * q := ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans (by omega)
      zify [hle] at hge
      omega

/-- **HEADLINE THEOREM 2 — Exact Minimum Weight of `C_1(2, q)^⊥` for Every Odd Prime Power `q = p^e`:**
Every nonzero dual codeword has support size `≥ 2q - (q - p)/(p - 1)`, and equality is achieved! -/
theorem plane_dual_min_weight_exact (hp3 : 3 ≤ p) :
    (∀ (w : Point2 K → ZMod p), IsDualCodeword w → (wordSupp w).Nonempty →
      2 * Fintype.card K - (Fintype.card K - p) / (p - 1) ≤ (wordSupp w).card) ∧
    (∃ (w : Point2 K → ZMod p), IsDualCodeword w ∧ (wordSupp w).Nonempty ∧
      (wordSupp w).card = 2 * Fintype.card K - (Fintype.card K - p) / (p - 1)) := by
  refine ⟨fun w hw hne => (plane_dual_min_weight_lower_bound hp3 hw hne).2, ?_⟩
  obtain ⟨w, hw, hcard⟩ := exists_dual_codeword_of_weight_d0 (K := K) (p := p)
  have hne : (wordSupp w).Nonempty := by
    rw [← Finset.card_pos, hcard]
    obtain ⟨e, _, he⟩ := FiniteField.card K p
    have hqp : p ≤ Fintype.card K := by rw [he]; exact Nat.le_self_pow (PNat.ne_zero e) p
    have hle : (Fintype.card K - p) / (p - 1) ≤ Fintype.card K :=
      (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    omega
  exact ⟨w, hw, hne, hcard⟩

end

end CrossingAndBounds

#print axioms plane_dual_two_symbols
#print axioms plane_dual_min_weight_lower_bound
#print axioms plane_dual_min_weight_exact

end Gnomon.TwoSigns
