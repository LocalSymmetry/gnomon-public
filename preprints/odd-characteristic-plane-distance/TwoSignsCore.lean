import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Core Algebraic & Arithmetic Pillars of the Odd-Characteristic Plane Distance Theorem (`TwoSigns`)

Machine-checked in Lean 4.33.0 + Mathlib (zero `sorry`, standard axioms only):
1. **Layers 2 & 8 (`WeightedExcess`, `ScaleAverage`, `PlaneLowerBound`):**
   - Exact opposite-scale excess bound `D₁ + D₂ ≤ (p - 2) h < q`,
   - Prime-field lower bound `d ≥ 2p`,
   - Elimination of `s ≥ 4` distinct nonzero symbols for all odd `p ≥ 3, q ≥ p²`,
   - Core §3 lower bound `(p - 1) * d ≥ (2 * p - 3) * q + p` (i.e. `d ≥ 2q - h`),
   - Exact equality parameters `D = (p - 2) δ`, `0 ≤ 2 δ ≤ h`, and `2 D < b`.
2. **Layer 3 (`GridInterpolation`):**
   - Exact multivariate finite-grid injectivity over any finite field `K`.
3. **Layer 6 (`IncidenceQuotient` — P0 Delicacy #1, localization-free):**
   - Exact vanishing `phiCross incRel = 0`,
   - Exact kernel `phiCross A = 0 ↔ incRel ∣ A`,
   - Exact `Y₀`-saturation `X 0 ∣ phiCross A → A ∈ Ideal.span {Y0, incRel}`,
   - Exact denominator removal `X 0 ^ r * f = phiCross A → ∃ B, f = phiCross B`.
4. **Layer 7 (`ResidueSeparation` — P0 Delicacy #2):**
   - Exact modulo-`p` residue-degree injectivity proving
     `∑ j ∈ Finset.range (n + 1), c j * X 1 ^ j * (-X 0) ^ (n - j) = 0 → ∀ j ≤ n, c j = 0`
     whenever `n < p` and every `c j` is supported on `p`-divisible exponents (hence `f_i ≠ 0`).
-/

namespace Gnomon.TwoSigns

open MvPolynomial

/-! ## Section 1: Layers 2 & 8 — Weighted Excess, Scale Averaging & Plane Lower Bound -/

section Arithmetic

lemma h_ge_p {p q h : ℤ} (hp : 3 ≤ p) (hq : p * p ≤ q) (hrel : (p - 1) * h = q - p) :
    p ≤ h := by
  have h1 : (p - 1) * p ≤ (p - 1) * h := by nlinarith
  nlinarith

theorem excess_sum_lt_q {p q h d D1 D2 : ℤ}
    (hp : 3 ≤ p) (hq : p * p ≤ q) (hrel : (p - 1) * h = q - p)
    (hd : d ≤ 2 * q - h)
    (hsum : D1 + D2 = p * d - 2 * (p - 1) * q - 2 * p) :
    D1 + D2 ≤ (p - 2) * h ∧ D1 + D2 < q := by
  have hh : p ≤ h := h_ge_p hp hq hrel
  have hle : D1 + D2 ≤ (p - 2) * h := by nlinarith
  have hlt : (p - 2) * h < q := by nlinarith
  exact ⟨hle, lt_of_le_of_lt hle hlt⟩

theorem prime_field_lower_bound {p d D1 D2 : ℤ}
    (hp : 3 ≤ p) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hsum : D1 + D2 = p * d - 2 * (p - 1) * p - 2 * p) :
    2 * p ≤ d := by
  nlinarith

theorem exclude_ge_four_symbols {p q h d s : ℤ}
    (hp : 3 ≤ p) (hq : p * p ≤ q) (hrel : (p - 1) * h = q - p)
    (hd : d ≤ 2 * q - h) (hs : 4 ≤ s)
    (havg : 2 * s * (q + 1) ≤ 2 * d + s * (p * d - 2 * (p - 1) * q - 2 * p) + 2 * s * (p - 2)) :
    False := by
  have hh : p ≤ h := h_ge_p hp hq hrel
  have hpos : 0 ≤ 2 * p * q + 6 - p * d := by nlinarith
  have h2 : s * (2 * p * q + 6 - p * d) ≤ 2 * d := by nlinarith
  have h3 : 4 * (2 * p * q + 6 - p * d) ≤ s * (2 * p * q + 6 - p * d) := by nlinarith
  have h4 : (2 * p + 1) * d < 4 * p * q + 12 := by nlinarith
  nlinarith

theorem plane_lower_bound {p q h d a b D m : ℤ}
    (hp : 3 ≤ p) (hrel : (p - 1) * h = q - p)
    (hab : a + b = d)
    (hD : D = a + (p - 1) * b - (p - 1) * q - p)
    (hlow : q + 1 - a ≤ m)
    (hhigh : (p - 2) * m ≤ D + (p - 2)) :
    (p - 1) * d ≥ (2 * p - 3) * q + p ∧ 2 * q - h ≤ d := by
  have hcore : (p - 1) * d ≥ (2 * p - 3) * q + p := by nlinarith
  have hd0 : 2 * q - h ≤ d := by nlinarith
  exact ⟨hcore, hd0⟩

theorem equality_parameters {p q h a b D : ℤ}
    (hp : 3 ≤ p) (hq : p * p ≤ q) (hrel : (p - 1) * h = q - p)
    (hab : a + b = 2 * q - h) (hge : b ≤ a)
    (hD : D = a + (p - 1) * b - (p - 1) * q - p)
    (hD0 : 0 ≤ D) :
    let δ := q - a
    D = (p - 2) * δ ∧ 0 ≤ δ ∧ 2 * δ ≤ h ∧ 2 * D < b := by
  have hh : p ≤ h := h_ge_p hp hq hrel
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

end Arithmetic

/-! ## Section 2: Layer 3 — Multivariate Finite-Grid Injectivity over Any Finite Field -/

section GridInterpolation

theorem mvpoly_eq_zero_of_eval_eq_zero {K : Type*} [Field K] [Fintype K] :
    ∀ {k : ℕ} (F : MvPolynomial (Fin k) K),
      (∀ i : Fin k, F.degreeOf i < Fintype.card K) →
      (∀ x : Fin k → K, MvPolynomial.eval x F = 0) →
      F = 0
  | 0, F, _, heval => by
      have h0 : MvPolynomial.eval Fin.elim0 F = 0 := heval Fin.elim0
      have hconst : F = MvPolynomial.C (F.coeff 0) := by
        ext m
        have hm : m = 0 := by ext i; exact Fin.elim0 i
        subst hm
        simp
      have hev : MvPolynomial.eval Fin.elim0 F = F.coeff 0 := by
        conv_lhs => rw [hconst]
        simp
      rw [hconst, ← hev, h0, map_zero]
  | k + 1, F, hdeg, heval => by
      let P : Polynomial (MvPolynomial (Fin k) K) := MvPolynomial.finSuccEquiv K k F
      have hPdeg_le : P.natDegree ≤ F.degreeOf 0 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro j hj
        ext m
        rw [MvPolynomial.coeff_zero, show P.coeff j = (MvPolynomial.finSuccEquiv K k F).coeff j from rfl,
          MvPolynomial.finSuccEquiv_coeff_coeff]
        by_contra hne
        have hmem : m.cons j ∈ F.support := MvPolynomial.mem_support_iff.mpr hne
        have hle := MvPolynomial.monomial_le_degreeOf 0 hmem
        simp only [Finsupp.cons_zero] at hle
        omega
      have hPdeg : P.natDegree < Fintype.card K := lt_of_le_of_lt hPdeg_le (hdeg 0)
      have hmap_zero : ∀ y : Fin k → K, P.map (MvPolynomial.eval y) = 0 := by
        intro y
        set Q : Polynomial K := P.map (MvPolynomial.eval y)
        by_contra hQne
        have hroots : ∀ a : K, a ∈ Q.roots := by
          intro a
          rw [Polynomial.mem_roots hQne, Polynomial.IsRoot.def]
          have h1 := heval (Fin.cons a y)
          have h2 : MvPolynomial.eval (Fin.cons a y) F =
              Polynomial.eval a (P.map (MvPolynomial.eval y)) := by
            simpa [P] using MvPolynomial.eval_eq_eval_mv_eval' y a F
          rw [← h2]; exact h1
        have hcard : Fintype.card K ≤ Q.roots.card := by
          classical
          have hsub : (Finset.univ : Finset K).val ≤ Q.roots := by
            rw [Multiset.le_iff_count]
            intro a
            have h1 : Multiset.count a (Finset.univ : Finset K).val = 1 := by simp
            rw [h1]
            exact Nat.succ_le_of_lt (Multiset.count_pos.mpr (hroots a))
          simpa using Multiset.card_le_card hsub
        have hdegQ : Q.natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
        have hle := Polynomial.card_roots' Q
        omega
      have hPzero : ∀ j : ℕ, P.coeff j = 0 := by
        intro j
        apply mvpoly_eq_zero_of_eval_eq_zero (P.coeff j)
        · intro i
          have hle : (P.coeff j).degreeOf i ≤ F.degreeOf i.succ := by
            rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
            apply Finset.sup_le
            intro m hm
            have hmem : m.cons j ∈ F.support :=
              (MvPolynomial.mem_support_coeff_finSuccEquiv (f := F) (i := j) (m := m)).mp hm
            have hsup := Finset.le_sup (f := fun s : Fin (k + 1) →₀ ℕ => s i.succ) hmem
            simpa using hsup
          exact lt_of_le_of_lt hle (hdeg i.succ)
        · intro y
          have hmy := congrArg (fun q : Polynomial K => q.coeff j) (hmap_zero y)
          simpa [Polynomial.coeff_map] using hmy
      have hP0 : P = 0 := Polynomial.ext (fun j => by simpa using hPzero j)
      exact (MvPolynomial.finSuccEquiv K k).injective (by simpa [P] using hP0)

end GridInterpolation

/-! ## Section 3: Layer 6 — Cross-Product Incidence Ring Kernel, Saturation & Denominator Removal -/

section IncidenceQuotient

noncomputable section

/-- Six-variable ring `K[Y₀, Y₁, Y₂, Z₀, Z₁, Z₂]` (indices `0..2` = `Y`, `3..5` = `Z`). -/
abbrev R6 (K : Type*) [CommRing K] := MvPolynomial (Fin 6) K

/-- Target ring `K[Y₀, Y₁, Y₂, x₀, x₁, x₂]` (indices `0..2` = `Y`, `3..5` = `x`). -/
abbrev S6 (K : Type*) [CommRing K] := MvPolynomial (Fin 6) K

variable {K : Type*} [Field K]

def Y0 : R6 K := X 0
def Y1 : R6 K := X 1
def Y2 : R6 K := X 2
def Z0 : R6 K := X 3
def Z1 : R6 K := X 4
def Z2 : R6 K := X 5

/-- The incidence relation `R = Y₀ Z₀ + Y₁ Z₁ + Y₂ Z₂`. -/
def incRel : R6 K := Y0 * Z0 + Y1 * Z1 + Y2 * Z2

/-- Cross-product substitution `φ : K[Y, Z] → K[Y, x]`: `Y ↦ Y`, `Z ↦ x × Y`. -/
def phiCross : R6 K →+* S6 K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin 6 =>
    match i with
    | ⟨0, _⟩ => X 0
    | ⟨1, _⟩ => X 1
    | ⟨2, _⟩ => X 2
    | ⟨3, _⟩ => X 4 * X 2 - X 5 * X 1
    | ⟨4, _⟩ => X 5 * X 0 - X 3 * X 2
    | ⟨5, _⟩ => X 3 * X 1 - X 4 * X 0

@[simp] lemma phiCross_Y0 : phiCross (K := K) Y0 = X 0 := by simp [phiCross, Y0]
@[simp] lemma phiCross_Y1 : phiCross (K := K) Y1 = X 1 := by simp [phiCross, Y1]
@[simp] lemma phiCross_Y2 : phiCross (K := K) Y2 = X 2 := by simp [phiCross, Y2]
@[simp] lemma phiCross_Z0 : phiCross (K := K) Z0 = X 4 * X 2 - X 5 * X 1 := by simp [phiCross, Z0]
@[simp] lemma phiCross_Z1 : phiCross (K := K) Z1 = X 5 * X 0 - X 3 * X 2 := by simp [phiCross, Z1]
@[simp] lemma phiCross_Z2 : phiCross (K := K) Z2 = X 3 * X 1 - X 4 * X 0 := by simp [phiCross, Z2]

/-- `φ(Y₀ Z₀ + Y₁ Z₁ + Y₂ Z₂) = 0`. -/
theorem phiCross_incRel : phiCross (K := K) incRel = 0 := by
  simp only [incRel, map_add, map_mul, phiCross_Y0, phiCross_Y1, phiCross_Y2,
    phiCross_Z0, phiCross_Z1, phiCross_Z2]
  ring

/-- Setting variable `i` to `0` defines a ring endomorphism whose kernel is precisely `(X i)`. -/
def killVar {n : ℕ} (i : Fin n) :
    MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun j => if j = i then 0 else X j

lemma coeff_killVar {n : ℕ} (i : Fin n) (f : MvPolynomial (Fin n) K) (m : Fin n →₀ ℕ) :
    (killVar i f).coeff m = if m i = 0 then f.coeff m else 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [killVar, MvPolynomial.eval₂Hom_monomial]
    by_cases hdi : d i = 0
    · have hprod : d.prod (fun j e => (if j = i then (0 : MvPolynomial (Fin n) K) else X j) ^ e) =
          d.prod (fun j e => (X j : MvPolynomial (Fin n) K) ^ e) := by
        apply Finsupp.prod_congr
        intro j hj
        have hji : j ≠ i := fun h => by subst h; exact Finsupp.mem_support_iff.mp hj hdi
        simp [hji]
      rw [hprod, ← MvPolynomial.monomial_eq, MvPolynomial.coeff_monomial]
      by_cases hdm : d = m
      · subst hdm; simp [hdi]
      · simp [hdm]
    · have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr hdi
      have hzero : d.prod (fun j e => (if j = i then (0 : MvPolynomial (Fin n) K) else X j) ^ e) = 0 := by
        rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hmem]
        simp [zero_pow hdi]
      rw [hzero, mul_zero, MvPolynomial.coeff_zero, MvPolynomial.coeff_monomial]
      split_ifs with hm hdm
      · exfalso; subst hdm; exact hdi hm
      · rfl
      · rfl
  | add f g hf hg =>
    simp only [map_add, MvPolynomial.coeff_add, hf, hg]
    split_ifs <;> ring

lemma killVar_eq_zero_iff_dvd {n : ℕ} (i : Fin n) (f : MvPolynomial (Fin n) K) :
    killVar i f = 0 ↔ X i ∣ f := by
  constructor
  · intro h
    have hzero : ∀ m : Fin n →₀ ℕ, m i = 0 → f.coeff m = 0 := by
      intro m hm
      have h1 := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff m) h
      rw [coeff_killVar, if_pos hm, MvPolynomial.coeff_zero] at h1
      exact h1
    refine ⟨∑ m ∈ f.support.filter (fun m => m i ≠ 0),
      MvPolynomial.monomial (m - Finsupp.single i 1) (f.coeff m), ?_⟩
    ext m
    rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ d ∈ f.support.filter (fun d => d i ≠ 0),
        (X i * MvPolynomial.monomial (d - Finsupp.single i 1) (f.coeff d)).coeff m =
          if d = m then f.coeff d else 0 := by
      intro d hd
      have hdi : d i ≠ 0 := (Finset.mem_filter.mp hd).2
      have hadd : Finsupp.single i 1 + (d - Finsupp.single i 1) = d := by
        ext j
        by_cases hji : j = i
        · subst hji; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [Ne.symm hji]
      have hX : (X i : MvPolynomial (Fin n) K) = MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl
      rw [hX, MvPolynomial.monomial_mul, one_mul, hadd, MvPolynomial.coeff_monomial]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hmem : m ∈ f.support.filter (fun d => d i ≠ 0)
    · rw [if_pos hmem]
    · rw [if_neg hmem]
      by_cases hmi : m i = 0
      · exact hzero m hmi
      · have : m ∉ f.support := fun hs => hmem (Finset.mem_filter.mpr ⟨hs, hmi⟩)
        exact MvPolynomial.notMem_support_iff.mp this
  · rintro ⟨g, rfl⟩
    simp [killVar]

lemma dvd_of_killVar_eq_zero_add {n : ℕ} (i : Fin n) (f : MvPolynomial (Fin n) K) :
    ∃ q : MvPolynomial (Fin n) K, f = killVar i f + X i * q := by
  have hk : killVar i (f - killVar i f) = 0 := by
    ext m
    simp only [map_sub, MvPolynomial.coeff_sub, coeff_killVar, MvPolynomial.coeff_zero]
    split_ifs <;> simp
  obtain ⟨q, hq⟩ := (killVar_eq_zero_iff_dvd i (f - killVar i f)).mp hk
  exact ⟨q, by linear_combination hq⟩

lemma degreeOf_zero_of_mul {n : ℕ} (i : Fin n) {f g : MvPolynomial (Fin n) K}
    (hf : f.degreeOf i = 0) (hg : g.degreeOf i = 0) : (f * g).degreeOf i = 0 :=
  Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le i f g).trans (by rw [hf, hg]))

lemma degreeOf_zero_of_add {n : ℕ} (i : Fin n) {f g : MvPolynomial (Fin n) K}
    (hf : f.degreeOf i = 0) (hg : g.degreeOf i = 0) : (f + g).degreeOf i = 0 :=
  Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le i f g).trans (by rw [hf, hg]; exact (max_self 0).le))

lemma degreeOf_zero_of_neg {n : ℕ} (i : Fin n) {f : MvPolynomial (Fin n) K}
    (hf : f.degreeOf i = 0) : (-f).degreeOf i = 0 := by
  have h1 : (-f : MvPolynomial (Fin n) K) = MvPolynomial.C (-1) * f := by simp
  rw [h1]
  exact degreeOf_zero_of_mul i (MvPolynomial.degreeOf_C (-1) i) hf

lemma degreeOf_zero_of_pow {n : ℕ} (i : Fin n) {f : MvPolynomial (Fin n) K} (k : ℕ)
    (hf : f.degreeOf i = 0) : (f ^ k).degreeOf i = 0 :=
  Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pow_le i f k).trans (by rw [hf, mul_zero]))

lemma degreeOf_zero_of_finset_sum {n : ℕ} {ι : Type*} (i : Fin n) (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) K) (hf : ∀ a ∈ s, (f a).degreeOf i = 0) :
    (∑ a ∈ s, f a).degreeOf i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha iht =>
    rw [Finset.sum_insert ha]
    exact degreeOf_zero_of_add i (hf a (Finset.mem_insert_self _ _))
      (iht (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

lemma degreeOf_zero_of_finset_prod {n : ℕ} {ι : Type*} (i : Fin n) (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) K) (hf : ∀ a ∈ s, (f a).degreeOf i = 0) :
    (∏ a ∈ s, f a).degreeOf i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha iht =>
    rw [Finset.prod_insert ha]
    exact degreeOf_zero_of_mul i (hf a (Finset.mem_insert_self _ _))
      (iht (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

/-- Monomial-shift injectivity: replacing variables `j₁, j₂` by `X r * X j₁, X r * X j₂`
is injective on all polynomials in `K[X₀, …, X_{n-1}]`. -/
lemma scale_two_vars_injective {n : ℕ} (r j₁ j₂ : Fin n) (h1 : j₁ ≠ r) (h2 : j₂ ≠ r) (h12 : j₁ ≠ j₂)
    (P : MvPolynomial (Fin n) K)
    (h : MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => if i = j₁ then X r * X j₁ else if i = j₂ then X r * X j₂ else X i) P = 0) :
    P = 0 := by
  set φ := MvPolynomial.eval₂Hom (R := K) MvPolynomial.C
      (fun i : Fin n => if i = j₁ then X r * X j₁ else if i = j₂ then X r * X j₂ else X i)
  have hshift : ∀ d : Fin n →₀ ℕ,
      φ (MvPolynomial.monomial d (1 : K)) =
        MvPolynomial.monomial (d + Finsupp.single r (d j₁ + d j₂)) (1 : K) := by
    intro d
    rw [MvPolynomial.eval₂Hom_monomial, map_one, one_mul]
    have hprod : d.prod (fun i e => (if i = j₁ then X r * X j₁ else if i = j₂ then X r * X j₂ else X i : MvPolynomial (Fin n) K) ^ e) =
        X r ^ (d j₁ + d j₂) * d.prod (fun i e => (X i : MvPolynomial (Fin n) K) ^ e) := by
      have hfactor : ∀ i e,
          (if i = j₁ then X r * X j₁ else if i = j₂ then X r * X j₂ else X i : MvPolynomial (Fin n) K) ^ e =
            (X r ^ (if i = j₁ ∨ i = j₂ then e else 0)) * (X i ^ e) := by
        intro i e
        by_cases hi1 : i = j₁
        · subst hi1; simp [mul_pow]
        · by_cases hi2 : i = j₂
          · subst hi2; simp [hi1, mul_pow]
          · simp [hi1, hi2]
      rw [Finsupp.prod, Finset.prod_congr rfl (fun i _ => hfactor i (d i)), Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have h1' : (d.support.filter (fun i => i = j₁ ∨ i = j₂)) =
          (if d j₁ = 0 then ∅ else {j₁}) ∪ (if d j₂ = 0 then ∅ else {j₂}) := by
        ext i
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_union]
        by_cases hj1 : d j₁ = 0 <;> by_cases hj2 : d j₂ = 0
        · simp only [hj1, hj2, ↓reduceIte, Finset.notMem_empty, or_self, iff_false, not_and, not_or]
          intro hdi; exact ⟨fun h => by subst h; exact hdi hj1, fun h => by subst h; exact hdi hj2⟩
        · simp only [hj1, hj2, ↓reduceIte, Finset.notMem_empty, Finset.mem_singleton, false_or]
          constructor
          · rintro ⟨hdi, rfl | rfl⟩
            · exact absurd hj1 hdi
            · rfl
          · rintro rfl; exact ⟨hj2, Or.inr rfl⟩
        · simp only [hj1, hj2, ↓reduceIte, Finset.notMem_empty, Finset.mem_singleton, or_false]
          constructor
          · rintro ⟨hdi, rfl | rfl⟩
            · rfl
            · exact absurd hj2 hdi
          · rintro rfl; exact ⟨hj1, Or.inl rfl⟩
        · simp only [hj1, hj2, ↓reduceIte, Finset.mem_singleton]
          constructor
          · exact And.right
          · rintro (rfl | rfl)
            · exact ⟨hj1, Or.inl rfl⟩
            · exact ⟨hj2, Or.inr rfl⟩
      rw [h1']
      by_cases hj1 : d j₁ = 0 <;> by_cases hj2 : d j₂ = 0
      · simp [hj1, hj2]
      · simp [hj1, hj2]
      · simp [hj1, hj2]
      · simp [hj1, hj2, Finset.sum_pair h12]
    rw [hprod]
    have hm1 : d.prod (fun i e => (X i : MvPolynomial (Fin n) K) ^ e) = MvPolynomial.monomial d 1 := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul]
    rw [hm1, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, add_comm]
  ext d
  rw [MvPolynomial.coeff_zero]
  have h1' := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff (d + Finsupp.single r (d j₁ + d j₂))) h
  rw [MvPolynomial.coeff_zero] at h1'
  rw [P.as_sum, map_sum, MvPolynomial.coeff_sum] at h1'
  have hterm : ∀ e ∈ P.support,
      (φ (MvPolynomial.monomial e (P.coeff e))).coeff (d + Finsupp.single r (d j₁ + d j₂)) =
        if e = d then P.coeff e else 0 := by
    intro e _
    have hm : MvPolynomial.monomial e (P.coeff e) = MvPolynomial.C (P.coeff e) * MvPolynomial.monomial e 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hm, map_mul, MvPolynomial.eval₂Hom_C, hshift e, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    have hinj : e + Finsupp.single r (e j₁ + e j₂) = d + Finsupp.single r (d j₁ + d j₂) ↔ e = d := by
      constructor
      · intro heq
        have hj1 : e j₁ = d j₁ := by
          have := congrArg (fun f : Fin n →₀ ℕ => f j₁) heq
          simpa [Finsupp.single_apply, h1.symm] using this
        have hj2 : e j₂ = d j₂ := by
          have := congrArg (fun f : Fin n →₀ ℕ => f j₂) heq
          simpa [Finsupp.single_apply, h2.symm] using this
        rw [hj1, hj2] at heq
        exact add_right_cancel heq
      · rintro rfl; rfl
    exact if_congr hinj rfl rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h1'
  by_cases hd : d ∈ P.support
  · simpa [hd] using h1'
  · exact MvPolynomial.notMem_support_iff.mp hd

/-- Elimination of `Z₀` (`X 3`) modulo `incRel` after scaling by `Y₀^d`:
every `A ∈ K[Y, Z]` satisfies `Y₀^d * A = B + Q * incRel` with `B.degreeOf 3 = 0`. -/
lemma elim_Z0 (A : R6 K) :
    ∃ (d : ℕ) (B Q : R6 K),
      (Y0 : R6 K) ^ d * A = B + Q * incRel ∧ B.degreeOf 3 = 0 := by
  set d := A.degreeOf 3
  let term_rem (m : Fin 6 →₀ ℕ) : R6 K :=
    MvPolynomial.C (A.coeff m) *
      (Y0 : R6 K) ^ (d - m 3) * (-(Y1 * Z1 + Y2 * Z2)) ^ (m 3) *
      (m.erase 3).prod (fun i e => (X i : R6 K) ^ e)
  have hterm_dvd : ∀ m ∈ A.support,
      incRel ∣ (Y0 : R6 K) ^ d * MvPolynomial.monomial m (A.coeff m) - term_rem m := by
    intro m hm
    have hle : m 3 ≤ d := MvPolynomial.monomial_le_degreeOf 3 hm
    have hsplit : MvPolynomial.monomial m (A.coeff m) =
        MvPolynomial.C (A.coeff m) * Z0 ^ (m 3) * (m.erase 3).prod (fun i e => (X i : R6 K) ^ e) := by
      have hsum : Finsupp.single (3 : Fin 6) (m 3) + m.erase 3 = m := by
        ext i
        by_cases hi : i = 3
        · subst hi; simp
        · simp [Ne.symm hi, Finsupp.erase_ne hi]
      have hm_er : (m.erase 3).prod (fun i e => (X i : R6 K) ^ e) = MvPolynomial.monomial (m.erase 3) 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul]
      rw [hm_er, Z0, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.monomial_mul, mul_one, hsum]
    have hpow : (Y0 : R6 K) ^ d = (Y0 : R6 K) ^ (d - m 3) * (Y0 : R6 K) ^ (m 3) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hsub : (Y0 : R6 K) ^ d * MvPolynomial.monomial m (A.coeff m) - term_rem m =
        MvPolynomial.C (A.coeff m) * (Y0 : R6 K) ^ (d - m 3) *
          ((Y0 * Z0) ^ (m 3) - (-(Y1 * Z1 + Y2 * Z2)) ^ (m 3)) *
          (m.erase 3).prod (fun i e => (X i : R6 K) ^ e) := by
      rw [hsplit, hpow, mul_pow]
      dsimp only [term_rem]
      ring
    rw [hsub]
    have hdvd0 : (incRel : R6 K) ∣ (Y0 * Z0) ^ (m 3) - (-(Y1 * Z1 + Y2 * Z2)) ^ (m 3) := by
      have heq : (Y0 : R6 K) * Z0 - (-(Y1 * Z1 + Y2 * Z2)) = incRel := by unfold incRel; ring
      rw [← heq]
      exact sub_dvd_pow_sub_pow _ _ _
    rcases hdvd0 with ⟨q, hq⟩
    refine ⟨MvPolynomial.C (A.coeff m) * (Y0 : R6 K) ^ (d - m 3) * q *
      (m.erase 3).prod (fun i e => (X i : R6 K) ^ e), ?_⟩
    rw [hq]; ring
  let B : R6 K := ∑ m ∈ A.support, term_rem m
  have hB_deg : B.degreeOf 3 = 0 := by
    apply degreeOf_zero_of_finset_sum 3 A.support term_rem
    intro s _
    have hC : (MvPolynomial.C (A.coeff s) : R6 K).degreeOf 3 = 0 := MvPolynomial.degreeOf_C _ 3
    have hY0 : ((Y0 : R6 K) ^ (d - s 3)).degreeOf 3 = 0 := by
      rw [Y0]; exact MvPolynomial.degreeOf_X_pow_of_ne (d - s 3) (by decide)
    have hY1Z1 : ((-(Y1 * Z1 + Y2 * Z2) : R6 K) ^ (s 3)).degreeOf 3 = 0 := by
      apply degreeOf_zero_of_pow 3
      apply degreeOf_zero_of_neg 3
      apply degreeOf_zero_of_add 3
      · exact degreeOf_zero_of_mul 3
          (MvPolynomial.degreeOf_X_of_ne (by decide)) (MvPolynomial.degreeOf_X_of_ne (by decide))
      · exact degreeOf_zero_of_mul 3
          (MvPolynomial.degreeOf_X_of_ne (by decide)) (MvPolynomial.degreeOf_X_of_ne (by decide))
    have hprod : ((s.erase 3).prod (fun i e => (X i : R6 K) ^ e)).degreeOf 3 = 0 := by
      rw [Finsupp.prod]
      apply degreeOf_zero_of_finset_prod 3
      intro a ha
      have ha3 : (3 : Fin 6) ≠ a := by
        intro h; subst h; exact (Finsupp.mem_support_iff.mp ha) (by simp)
      exact MvPolynomial.degreeOf_X_pow_of_ne _ ha3
    exact degreeOf_zero_of_mul 3
      (degreeOf_zero_of_mul 3 (degreeOf_zero_of_mul 3 hC hY0) hY1Z1) hprod
  have hdvd : incRel ∣ (Y0 : R6 K) ^ d * A - B := by
    have hsum_eq : (Y0 : R6 K) ^ d * A - B =
        ∑ m ∈ A.support, ((Y0 : R6 K) ^ d * MvPolynomial.monomial m (A.coeff m) - term_rem m) := by
      conv_lhs => rw [A.as_sum]
      rw [Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hsum_eq]
    exact Finset.dvd_sum hterm_dvd
  rcases hdvd with ⟨Q, hQ⟩
  exact ⟨d, B, Q, by linear_combination hQ, hB_deg⟩

/-- If `B ∈ K[Y₀, Y₁, Y₂, Z₁, Z₂]` (i.e. `B.degreeOf 3 = 0`) satisfies `phiCross B = 0`, then `B = 0`. -/
lemma phiCross_eq_zero_of_degreeOf_Z0_eq_zero (B : R6 K) (hB : B.degreeOf 3 = 0)
    (hphi : phiCross B = 0) : B = 0 := by
  let ψ : S6 K →+* R6 K :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin 6 =>
      match i with
      | ⟨0, _⟩ => X 0
      | ⟨1, _⟩ => X 1
      | ⟨2, _⟩ => X 2
      | ⟨3, _⟩ => 0
      | ⟨4, _⟩ => -X 5
      | ⟨5, _⟩ => X 4
  have hcomp : ψ (phiCross B) =
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin 6 => if i = 4 then X 0 * X 4 else if i = 5 then X 0 * X 5 else X i) B := by
    rw [B.as_sum, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hm3 : m 3 = 0 := by
      have hle := MvPolynomial.monomial_le_degreeOf 3 hm
      omega
    rw [phiCross, MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval₂Hom_monomial, map_mul,
      MvPolynomial.eval₂Hom_C, Finsupp.prod, Finsupp.prod, map_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hi3 : i ≠ 3 := fun h => by subst h; exact Finsupp.mem_support_iff.mp hi hm3
    fin_cases i
    · simp [ψ]
    · simp [ψ]
    · simp [ψ]
    · exact absurd rfl hi3
    · simp [ψ, mul_comm]
    · simp [ψ, mul_comm]
  have h0 : ψ (phiCross B) = 0 := by rw [hphi, map_zero]
  rw [hcomp] at h0
  exact scale_two_vars_injective (0 : Fin 6) 4 5 (by decide) (by decide) (by decide) B h0

/-- Exact divisibility of `incRel` by `Y0`: if `Y0 ∣ Q * incRel` then `Y0 ∣ Q` (since `killVar 0 incRel ≠ 0`). -/
lemma Y0_dvd_of_mul_incRel (Q : R6 K) (h : Y0 ∣ Q * incRel) : Y0 ∣ Q := by
  have hk : killVar 0 (Q * incRel) = 0 := (killVar_eq_zero_iff_dvd 0 _).mpr h
  rw [map_mul] at hk
  have hne : killVar (K := K) 0 incRel ≠ 0 := by
    intro h0
    let e14 : Fin 6 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 4 1
    have hc := congrArg (fun p : R6 K => p.coeff e14) h0
    rw [coeff_killVar, MvPolynomial.coeff_zero] at hc
    have h0' : e14 0 = 0 := by simp [e14]
    rw [if_pos h0'] at hc
    have hval : (incRel (K := K)).coeff e14 = 1 := by
      have hinc : (incRel (K := K)) =
          MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 3 1) 1 +
          MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 4 1) 1 +
          MvPolynomial.monomial (Finsupp.single 2 1 + Finsupp.single 5 1) 1 := by
        unfold incRel Y0 Z0 Y1 Z1 Y2 Z2
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      rw [hinc, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hne0 : (Finsupp.single (0 : Fin 6) 1 + Finsupp.single 3 1) ≠ e14 := by
        intro heq; have := congrArg (fun f : Fin 6 →₀ ℕ => f 0) heq; simp [e14] at this
      have hne2 : (Finsupp.single (2 : Fin 6) 1 + Finsupp.single 5 1) ≠ e14 := by
        intro heq; have := congrArg (fun f : Fin 6 →₀ ℕ => f 2) heq; simp [e14] at this
      rw [if_neg hne0, if_pos rfl, if_neg hne2]
      ring
    rw [hval] at hc
    exact one_ne_zero hc
  have hQ0 : killVar 0 Q = 0 := (mul_eq_zero.mp hk).resolve_right hne
  exact (killVar_eq_zero_iff_dvd 0 Q).mp hQ0

/-- **Kernel Theorem (Layer 6A):** `phiCross A = 0 ↔ incRel ∣ A`. -/
theorem phiCross_eq_zero_iff_dvd_incRel (A : R6 K) :
    phiCross A = 0 ↔ incRel ∣ A := by
  constructor
  · intro hphi
    obtain ⟨d, B, Q, heq, hBdeg⟩ := elim_Z0 A
    have hBphi : phiCross B = 0 := by
      have h1 := congrArg phiCross heq
      simp only [map_mul, map_pow, map_add, hphi, phiCross_incRel, mul_zero, add_zero] at h1
      exact h1.symm
    have hB0 : B = 0 := phiCross_eq_zero_of_degreeOf_Z0_eq_zero B hBdeg hBphi
    rw [hB0, zero_add] at heq
    clear hBphi hB0 hBdeg B hphi
    induction d generalizing Q with
    | zero =>
      simp only [pow_zero, one_mul] at heq
      exact ⟨Q, by rw [heq, mul_comm]⟩
    | succ d ih =>
      have hY0 : Y0 ∣ Q * incRel := ⟨(Y0 : R6 K) ^ d * A, by rw [← heq, pow_succ', mul_assoc]⟩
      obtain ⟨Q', hQ'⟩ := Y0_dvd_of_mul_incRel Q hY0
      have heq' : (Y0 : R6 K) ^ d * A = Q' * incRel := by
        apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 6) (R := K))
        calc Y0 * ((Y0 : R6 K) ^ d * A) = (Y0 : R6 K) ^ (d + 1) * A := by rw [pow_succ', mul_assoc]
          _ = Q * incRel := heq
          _ = Y0 * (Q' * incRel) := by rw [hQ', mul_assoc]
      exact ih Q' heq'
  · rintro ⟨Q, rfl⟩
    rw [map_mul, phiCross_incRel, zero_mul]

/-- Auxiliary elimination of `Z₁` (`X 4`) modulo `Y₁ Z₁ + Y₂ Z₂` after scaling by `Y₁^d`. -/
lemma elim_Z1_mod_Y0 (A : R6 K) (hA0 : A.degreeOf 0 = 0) :
    ∃ (d : ℕ) (B Q : R6 K),
      (Y1 : R6 K) ^ d * A = B + Q * (Y1 * Z1 + Y2 * Z2) ∧ B.degreeOf 0 = 0 ∧ B.degreeOf 4 = 0 := by
  set d := A.degreeOf 4
  let rel0 : R6 K := Y1 * Z1 + Y2 * Z2
  let term_rem (m : Fin 6 →₀ ℕ) : R6 K :=
    MvPolynomial.C (A.coeff m) *
      (Y1 : R6 K) ^ (d - m 4) * (-(Y2 * Z2)) ^ (m 4) *
      (m.erase 4).prod (fun i e => (X i : R6 K) ^ e)
  have hterm_dvd : ∀ m ∈ A.support,
      rel0 ∣ (Y1 : R6 K) ^ d * MvPolynomial.monomial m (A.coeff m) - term_rem m := by
    intro m hm
    have hle : m 4 ≤ d := MvPolynomial.monomial_le_degreeOf 4 hm
    have hsplit : MvPolynomial.monomial m (A.coeff m) =
        MvPolynomial.C (A.coeff m) * Z1 ^ (m 4) * (m.erase 4).prod (fun i e => (X i : R6 K) ^ e) := by
      have hsum : Finsupp.single (4 : Fin 6) (m 4) + m.erase 4 = m := by
        ext i
        by_cases hi : i = 4
        · subst hi; simp
        · simp [Ne.symm hi, Finsupp.erase_ne hi]
      have hm_er : (m.erase 4).prod (fun i e => (X i : R6 K) ^ e) = MvPolynomial.monomial (m.erase 4) 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul]
      rw [hm_er, Z1, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.monomial_mul, mul_one, hsum]
    have hpow : (Y1 : R6 K) ^ d = (Y1 : R6 K) ^ (d - m 4) * (Y1 : R6 K) ^ (m 4) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hsub : (Y1 : R6 K) ^ d * MvPolynomial.monomial m (A.coeff m) - term_rem m =
        MvPolynomial.C (A.coeff m) * (Y1 : R6 K) ^ (d - m 4) *
          ((Y1 * Z1) ^ (m 4) - (-(Y2 * Z2)) ^ (m 4)) *
          (m.erase 4).prod (fun i e => (X i : R6 K) ^ e) := by
      rw [hsplit, hpow, mul_pow]; dsimp only [term_rem]; ring
    rw [hsub]
    have hdvd0 : rel0 ∣ (Y1 * Z1) ^ (m 4) - (-(Y2 * Z2)) ^ (m 4) := by
      have heq : (Y1 : R6 K) * Z1 - (-(Y2 * Z2)) = rel0 := by dsimp only [rel0]; ring
      rw [← heq]
      exact sub_dvd_pow_sub_pow _ _ _
    rcases hdvd0 with ⟨q, hq⟩
    refine ⟨MvPolynomial.C (A.coeff m) * (Y1 : R6 K) ^ (d - m 4) * q *
      (m.erase 4).prod (fun i e => (X i : R6 K) ^ e), ?_⟩
    rw [hq]; ring
  let B : R6 K := ∑ m ∈ A.support, term_rem m
  have hBdeg : ∀ idx : Fin 6, (idx = 0 ∨ idx = 4) → B.degreeOf idx = 0 := by
    intro idx hidx
    apply degreeOf_zero_of_finset_sum idx A.support term_rem
    intro m hm
    have hC : (MvPolynomial.C (A.coeff m) : R6 K).degreeOf idx = 0 := MvPolynomial.degreeOf_C _ idx
    have h1ne : idx ≠ 1 := by rcases hidx with rfl | rfl <;> decide
    have h2ne : idx ≠ 2 := by rcases hidx with rfl | rfl <;> decide
    have h5ne : idx ≠ 5 := by rcases hidx with rfl | rfl <;> decide
    have hY1 : ((Y1 : R6 K) ^ (d - m 4)).degreeOf idx = 0 := by
      rw [Y1]; exact MvPolynomial.degreeOf_X_pow_of_ne (d - m 4) h1ne
    have hY2Z2 : ((-(Y2 * Z2) : R6 K) ^ (m 4)).degreeOf idx = 0 := by
      apply degreeOf_zero_of_pow idx
      apply degreeOf_zero_of_neg idx
      exact degreeOf_zero_of_mul idx
        (MvPolynomial.degreeOf_X_of_ne h2ne) (MvPolynomial.degreeOf_X_of_ne h5ne)
    have hprod : ((m.erase 4).prod (fun i e => (X i : R6 K) ^ e)).degreeOf idx = 0 := by
      rw [Finsupp.prod]
      apply degreeOf_zero_of_finset_prod idx
      intro a ha
      have haidx : idx ≠ a := by
        rcases hidx with rfl | rfl
        · intro h; subst h
          have hm0 : m 0 = 0 := by have := MvPolynomial.monomial_le_degreeOf 0 hm; omega
          have hne0 := Finsupp.mem_support_iff.mp ha
          simp [Finsupp.erase_ne (by decide : (0 : Fin 6) ≠ 4), hm0] at hne0
        · intro h; subst h
          exact (Finsupp.mem_support_iff.mp ha) (by simp)
      exact MvPolynomial.degreeOf_X_pow_of_ne _ haidx
    exact degreeOf_zero_of_mul idx
      (degreeOf_zero_of_mul idx (degreeOf_zero_of_mul idx hC hY1) hY2Z2) hprod
  have hdvd : rel0 ∣ (Y1 : R6 K) ^ d * A - B := by
    have hsum_eq : (Y1 : R6 K) ^ d * A - B =
        ∑ m ∈ A.support, ((Y1 : R6 K) ^ d * MvPolynomial.monomial m (A.coeff m) - term_rem m) := by
      conv_lhs => rw [A.as_sum]
      rw [Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hsum_eq]
    exact Finset.dvd_sum hterm_dvd
  rcases hdvd with ⟨Q, hQ⟩
  exact ⟨d, B, Q, by linear_combination hQ, hBdeg 0 (Or.inl rfl), hBdeg 4 (Or.inr rfl)⟩

lemma Y1_dvd_of_mul_rel0 (Q : R6 K) (h : Y1 ∣ Q * (Y1 * Z1 + Y2 * Z2)) : Y1 ∣ Q := by
  have hk : killVar 1 (Q * (Y1 * Z1 + Y2 * Z2)) = 0 := (killVar_eq_zero_iff_dvd 1 _).mpr h
  rw [map_mul] at hk
  have hne : killVar (K := K) 1 (Y1 * Z1 + Y2 * Z2) ≠ 0 := by
    intro h0
    let e25 : Fin 6 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 5 1
    have hc := congrArg (fun p : R6 K => p.coeff e25) h0
    rw [coeff_killVar, MvPolynomial.coeff_zero] at hc
    have h1' : e25 1 = 0 := by simp [e25]
    rw [if_pos h1'] at hc
    have hval : (Y1 * Z1 + Y2 * Z2 : R6 K).coeff e25 = 1 := by
      have hrel : (Y1 * Z1 + Y2 * Z2 : R6 K) =
          MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 4 1) 1 +
          MvPolynomial.monomial (Finsupp.single 2 1 + Finsupp.single 5 1) 1 := by
        unfold Y1 Z1 Y2 Z2
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      rw [hrel, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hne1 : (Finsupp.single (1 : Fin 6) 1 + Finsupp.single 4 1) ≠ e25 := by
        intro heq; have := congrArg (fun f : Fin 6 →₀ ℕ => f 1) heq; simp [e25] at this
      rw [if_neg hne1, if_pos rfl]
      ring
    rw [hval] at hc
    exact one_ne_zero hc
  exact (killVar_eq_zero_iff_dvd 1 Q).mp ((mul_eq_zero.mp hk).resolve_right hne)

/-- **Y₀-Saturation Theorem (Layer 6B):**
If `X 0 ∣ phiCross A`, then `A ∈ Ideal.span {Y0, incRel}` (explicitly `A = Y0 * C + Q * incRel`). -/
theorem phiCross_Y0_saturation (A : R6 K) (h : X 0 ∣ phiCross A) :
    ∃ C Q : R6 K, A = Y0 * C + Q * incRel := by
  obtain ⟨C0, hsplit⟩ := dvd_of_killVar_eq_zero_add 0 A
  set A0 : R6 K := killVar 0 A
  have hA0_deg : A0.degreeOf 0 = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [MvPolynomial.degreeOf_le_iff]
    intro m hm
    by_contra hm0
    have hne : m 0 ≠ 0 := by omega
    have hcf := coeff_killVar 0 A m
    rw [if_neg hne] at hcf
    exact (MvPolynomial.mem_support_iff.mp hm) hcf
  have hA0_phi : X 0 ∣ phiCross A0 := by
    have h1 : phiCross A = phiCross A0 + X 0 * phiCross C0 := by
      have hX0 : phiCross (K := K) (X 0) = X 0 := phiCross_Y0
      conv_lhs => rw [hsplit]
      rw [map_add, map_mul, hX0]
    rcases h with ⟨g, hg⟩
    exact ⟨g - phiCross C0, by linear_combination hg - h1⟩
  obtain ⟨d, B, Q0, heq, hB0, hB4⟩ := elim_Z1_mod_Y0 A0 hA0_deg
  let ψ1 : S6 K →+* R6 K :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin 6 =>
      match i with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => X 1
      | ⟨2, _⟩ => X 2
      | ⟨3, _⟩ => X 5
      | ⟨4, _⟩ => 0
      | ⟨5, _⟩ => -X 3
  have hψ1_rel : ψ1 (phiCross (Y1 * Z1 + Y2 * Z2)) = 0 := by
    simp only [map_add, map_mul, phiCross_Y1, phiCross_Z1, phiCross_Y2, phiCross_Z2,
      map_sub, ψ1, MvPolynomial.eval₂Hom_X']
    ring
  have hψ1_A0 : ψ1 (phiCross A0) = 0 := by
    rcases hA0_phi with ⟨g, hg⟩
    rw [hg, map_mul]
    simp [ψ1]
  have hψ1_B : ψ1 (phiCross B) = 0 := by
    have h1 := congrArg (fun p => ψ1 (phiCross p)) heq
    rw [map_mul, map_mul, map_pow, map_pow, hψ1_A0, mul_zero,
      map_add, map_add, map_mul, map_mul, hψ1_rel, mul_zero, add_zero] at h1
    exact h1.symm
  have hcomp1 : ψ1 (phiCross B) =
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin 6 => if i = 3 then X 1 * X 3 else if i = 5 then X 1 * X 5 else X i) B := by
    rw [B.as_sum, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hm0 : m 0 = 0 := by have := MvPolynomial.monomial_le_degreeOf 0 hm; omega
    have hm4 : m 4 = 0 := by have := MvPolynomial.monomial_le_degreeOf 4 hm; omega
    rw [phiCross, MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval₂Hom_monomial, map_mul,
      MvPolynomial.eval₂Hom_C, Finsupp.prod, Finsupp.prod, map_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hi0 : i ≠ 0 := fun h => by subst h; exact Finsupp.mem_support_iff.mp hi hm0
    have hi4 : i ≠ 4 := fun h => by subst h; exact Finsupp.mem_support_iff.mp hi hm4
    fin_cases i
    · exact absurd rfl hi0
    · simp [ψ1]
    · simp [ψ1]
    · simp [ψ1, mul_comm]
    · exact absurd rfl hi4
    · simp [ψ1, mul_comm]
  rw [hcomp1] at hψ1_B
  have hBzero : B = 0 := scale_two_vars_injective (1 : Fin 6) 3 5 (by decide) (by decide) (by decide) B hψ1_B
  rw [hBzero, zero_add] at heq
  have hdvd_rel0 : (Y1 * Z1 + Y2 * Z2 : R6 K) ∣ A0 := by
    clear hψ1_B hcomp1 hBzero hB0 hB4 B hψ1_A0 hψ1_rel ψ1 hA0_phi hA0_deg
    induction d generalizing Q0 with
    | zero =>
      simp only [pow_zero, one_mul] at heq
      exact ⟨Q0, by rw [heq, mul_comm]⟩
    | succ d ih =>
      have hY1 : Y1 ∣ Q0 * (Y1 * Z1 + Y2 * Z2) := ⟨(Y1 : R6 K) ^ d * A0, by rw [← heq, pow_succ', mul_assoc]⟩
      obtain ⟨Q', hQ'⟩ := Y1_dvd_of_mul_rel0 Q0 hY1
      have heq' : (Y1 : R6 K) ^ d * A0 = Q' * (Y1 * Z1 + Y2 * Z2) := by
        apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (1 : Fin 6) (R := K))
        calc Y1 * ((Y1 : R6 K) ^ d * A0) = (Y1 : R6 K) ^ (d + 1) * A0 := by rw [pow_succ', mul_assoc]
          _ = Q0 * (Y1 * Z1 + Y2 * Z2) := heq
          _ = Y1 * (Q' * (Y1 * Z1 + Y2 * Z2)) := by rw [hQ', mul_assoc]
      exact ih Q' heq'
  rcases hdvd_rel0 with ⟨Q, hQ⟩
  refine ⟨C0 - Q * Z0, Q, ?_⟩
  have hA : A = A0 + Y0 * C0 := by simpa [A0, Y0] using hsplit
  rw [hA, hQ]
  unfold incRel
  ring

/-- **Denominator Removal Theorem (Layer 6C):**
If `X 0 ^ r * f = phiCross A` in `K[Y, x]`, then `f` already lies in the image of `phiCross`! -/
theorem phiCross_denominator_removal (r : ℕ) (f : S6 K) (A : R6 K)
    (h : (X 0 : S6 K) ^ r * f = phiCross A) :
    ∃ B : R6 K, f = phiCross B := by
  induction r generalizing A with
  | zero =>
    exact ⟨A, by simpa using h⟩
  | succ r ih =>
    have hdvd : X 0 ∣ phiCross A := ⟨(X 0 : S6 K) ^ r * f, by rw [← h, pow_succ', mul_assoc]⟩
    obtain ⟨C, Q, hAC⟩ := phiCross_Y0_saturation A hdvd
    have hstep : (X 0 : S6 K) ^ r * f = phiCross C := by
      apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 6) (R := K))
      calc X 0 * ((X 0 : S6 K) ^ r * f) = (X 0 : S6 K) ^ (r + 1) * f := by rw [pow_succ', mul_assoc]
        _ = phiCross A := h
        _ = phiCross (Y0 * C + Q * incRel) := by rw [hAC]
        _ = X 0 * phiCross C := by simp [phiCross_incRel]
    exact ih C hstep

end

end IncidenceQuotient

/-! ## Section 4: Layer 7 — Modulo-`p` Residue Separation (`f_i ≠ 0`) -/

section ResidueSeparation

/-- A bivariate polynomial `c ∈ K[u, v]` (`MvPolynomial (Fin 2) K`) has `p`-power exponents if every
monomial in its support has both exponents divisible by `p`. -/
def IsPPowerSupport {K : Type*} [CommRing K] (p : ℕ) (c : MvPolynomial (Fin 2) K) : Prop :=
  ∀ m ∈ c.support, p ∣ m 0 ∧ p ∣ m 1

/-- **Modulo-`p` Residue Separation Theorem (Layer 7):**
If `n < p` and each `c j ∈ K[u, v]` (`j ≤ n`) has `p`-divisible exponents, then
`∑ j ∈ Finset.range (n + 1), c j * (X 1)^j * (-X 0)^(n - j) = 0` forces `c j = 0` for all `j ≤ n`.
In `TwoSigns.md` §3, this proves the binary crossing form `f_i(u, v) = H_n(u, v; v, -u)` cannot vanish
identically whenever `H_n ≠ 0`. -/
theorem mod_p_residue_separation {K : Type*} [Field K] {p n : ℕ} (hn : n < p)
    (c : ℕ → MvPolynomial (Fin 2) K)
    (hsupp : ∀ j ≤ n, IsPPowerSupport p (c j))
    (hsum : ∑ j ∈ Finset.range (n + 1), c j * (X 1 : MvPolynomial (Fin 2) K) ^ j * (-X 0) ^ (n - j) = 0) :
    ∀ j ≤ n, c j = 0 := by
  intro j₀ hj₀
  ext m
  rw [MvPolynomial.coeff_zero]
  by_cases hm : m ∈ (c j₀).support
  · have hm_div := hsupp j₀ hj₀ m hm
    let M : Fin 2 →₀ ℕ := m + Finsupp.single 0 (n - j₀) + Finsupp.single 1 j₀
    have hM1 : M 1 % p = j₀ := by
      have h1 : M 1 = m 1 + j₀ := by simp [M]
      rw [h1, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hm_div.2, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (lt_of_le_of_lt hj₀ hn)]
    have hcoeff := congrArg (fun f : MvPolynomial (Fin 2) K => f.coeff M) hsum
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
    have hother : ∀ j ∈ Finset.range (n + 1), j ≠ j₀ →
        (c j * (X 1 : MvPolynomial (Fin 2) K) ^ j * (-X 0) ^ (n - j)).coeff M = 0 := by
      intro j hj hne
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [(c j).as_sum, Finset.sum_mul, Finset.sum_mul, MvPolynomial.coeff_sum]
      apply Finset.sum_eq_zero
      intro d hd
      have hd_div := hsupp j hjle d hd
      have hmon : MvPolynomial.monomial d ((c j).coeff d) * (X 1 : MvPolynomial (Fin 2) K) ^ j * (-X 0) ^ (n - j) =
          MvPolynomial.monomial (d + Finsupp.single 1 j + Finsupp.single 0 (n - j))
            (((c j).coeff d) * (-1 : K) ^ (n - j)) := by
        have hneg : (-X 0 : MvPolynomial (Fin 2) K) ^ (n - j) =
            MvPolynomial.C ((-1 : K) ^ (n - j)) * (X 0 : MvPolynomial (Fin 2) K) ^ (n - j) := by
          rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
        rw [hneg, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
        calc MvPolynomial.monomial d ((c j).coeff d) * MvPolynomial.monomial (Finsupp.single 1 j) 1 *
              (MvPolynomial.C ((-1 : K) ^ (n - j)) * MvPolynomial.monomial (Finsupp.single 0 (n - j)) 1)
            = MvPolynomial.C ((-1 : K) ^ (n - j)) *
                (MvPolynomial.monomial d ((c j).coeff d) * MvPolynomial.monomial (Finsupp.single 1 j) 1 *
                  MvPolynomial.monomial (Finsupp.single 0 (n - j)) 1) := by ring
          _ = MvPolynomial.monomial (d + Finsupp.single 1 j + Finsupp.single 0 (n - j))
                (((c j).coeff d) * (-1 : K) ^ (n - j)) := by
              rw [MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, MvPolynomial.C_mul_monomial]
              congr 1; ring
      rw [hmon, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        have hmod : ((d + Finsupp.single 1 j + Finsupp.single 0 (n - j) : Fin 2 →₀ ℕ) 1) % p = j := by
          have h1 : (d + Finsupp.single 1 j + Finsupp.single 0 (n - j) : Fin 2 →₀ ℕ) 1 = d 1 + j := by simp
          rw [h1, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hd_div.2, zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (lt_of_le_of_lt hjle hn)]
        rw [heq, hM1] at hmod
        exact hne hmod.symm
      · rfl
    rw [Finset.sum_eq_single j₀ hother (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj₀)) h)] at hcoeff
    rw [(c j₀).as_sum, Finset.sum_mul, Finset.sum_mul, MvPolynomial.coeff_sum] at hcoeff
    have hdiag : ∀ d ∈ (c j₀).support,
        (MvPolynomial.monomial d ((c j₀).coeff d) * (X 1 : MvPolynomial (Fin 2) K) ^ j₀ * (-X 0) ^ (n - j₀)).coeff M =
          if d = m then ((c j₀).coeff d) * (-1 : K) ^ (n - j₀) else 0 := by
      intro d _
      have hneg : (-X 0 : MvPolynomial (Fin 2) K) ^ (n - j₀) =
          MvPolynomial.C ((-1 : K) ^ (n - j₀)) * (X 0 : MvPolynomial (Fin 2) K) ^ (n - j₀) := by
        rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
      have hmon : MvPolynomial.monomial d ((c j₀).coeff d) * (X 1 : MvPolynomial (Fin 2) K) ^ j₀ * (-X 0) ^ (n - j₀) =
          MvPolynomial.monomial (d + Finsupp.single 0 (n - j₀) + Finsupp.single 1 j₀)
            (((c j₀).coeff d) * (-1 : K) ^ (n - j₀)) := by
        rw [hneg, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
        calc MvPolynomial.monomial d ((c j₀).coeff d) * MvPolynomial.monomial (Finsupp.single 1 j₀) 1 *
              (MvPolynomial.C ((-1 : K) ^ (n - j₀)) * MvPolynomial.monomial (Finsupp.single 0 (n - j₀)) 1)
            = MvPolynomial.C ((-1 : K) ^ (n - j₀)) *
                (MvPolynomial.monomial d ((c j₀).coeff d) * MvPolynomial.monomial (Finsupp.single 0 (n - j₀)) 1 *
                  MvPolynomial.monomial (Finsupp.single 1 j₀) 1) := by ring
          _ = MvPolynomial.monomial (d + Finsupp.single 0 (n - j₀) + Finsupp.single 1 j₀)
                (((c j₀).coeff d) * (-1 : K) ^ (n - j₀)) := by
              rw [MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, MvPolynomial.C_mul_monomial]
              congr 1; ring
      rw [hmon, MvPolynomial.coeff_monomial]
      have hinj : d + Finsupp.single 0 (n - j₀) + Finsupp.single 1 j₀ = M ↔ d = m := by
        constructor
        · intro heq; exact add_right_cancel (add_right_cancel heq)
        · rintro rfl; rfl
      exact if_congr hinj rfl rfl
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq', if_pos hm] at hcoeff
    have hsign : (-1 : K) ^ (n - j₀) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact (mul_eq_zero.mp hcoeff).resolve_right hsign
  · exact MvPolynomial.notMem_support_iff.mp hm

end ResidueSeparation

#print axioms excess_sum_lt_q
#print axioms prime_field_lower_bound
#print axioms exclude_ge_four_symbols
#print axioms plane_lower_bound
#print axioms equality_parameters
#print axioms mvpoly_eq_zero_of_eval_eq_zero
#print axioms phiCross_incRel
#print axioms phiCross_eq_zero_iff_dvd_incRel
#print axioms phiCross_Y0_saturation
#print axioms phiCross_denominator_removal
#print axioms mod_p_residue_separation

end Gnomon.TwoSigns
