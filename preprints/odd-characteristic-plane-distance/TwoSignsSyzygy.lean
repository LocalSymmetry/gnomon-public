import TwoSignsCore
import TwoSignsGeometry
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Gradient Syzygy `∇P = Q M`, Exponent Residue Homogeneity & Invariant Representation `Q = L_X(M)`

Layers 4, 5, and 6 assembly for `TwoSigns` Part A — completely UFD-free and localization-free:
1. Elementary Euler identity & Frobenius dot-product vanishing (`X · ∇P = 0`, `X^[q] · ∇P = 0`).
2. UFD-free integral syzygy: `X · V = 0 ∧ X^[q] · V = 0 → ∃ Q, V = Q • (X × X^[q])`,
   using explicit linear-factor division by `X 1` and `X 2 - c X 1` (`c ∈ K`).
3. Exact vanishing order `w_i - 1` of `Q` along any marked line `ℓ_i = 0` via `GL_3(K)` linear pullback.
4. Directional derivative vanishing `(dirDeriv v)^[p-1] Q = 0` → exponent residue sum `m 0 % p + m 1 % p + m 2 % p = p - 2`.
5. Curl identity → `Y · ∇Q = 0` → Frobenius slice + 1-variable `Polynomial` derivative invariance +
   `TwoSignsCore.phiCross_denominator_removal` → `Q = L(X; M)` with `p`-power homogeneous `X`-coefficients of degree `D`.
-/

namespace Gnomon.TwoSigns

open MvPolynomial
open scoped BigOperators Classical

abbrev Poly3 (K : Type*) [CommRing K] := MvPolynomial (Fin 3) K

section SyzygyCore

noncomputable section

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Cross product `M = X × X^{[q]}` in `K[X₀, X₁, X₂]`. -/
def Mvec (K : Type*) [Field K] [Fintype K] : Fin 3 → Poly3 K
  | ⟨0, _⟩ => X 1 * X 2 ^ Fintype.card K - X 2 * X 1 ^ Fintype.card K
  | ⟨1, _⟩ => X 2 * X 0 ^ Fintype.card K - X 0 * X 2 ^ Fintype.card K
  | ⟨2, _⟩ => X 0 * X 1 ^ Fintype.card K - X 1 * X 0 ^ Fintype.card K

omit [Fact p.Prime] in
lemma card_dvd_char : p ∣ Fintype.card K := by
  obtain ⟨e, _, he⟩ := FiniteField.card K p
  rw [he]; exact dvd_pow_self p (PNat.ne_zero e)

lemma prime_not_dvd_factorial {p : ℕ} (hp : Nat.Prime p) : ∀ n < p, ¬ p ∣ n.factorial
  | 0, _, h => hp.not_dvd_one (by simpa using h)
  | n + 1, hn, h => by
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · have := Nat.le_of_dvd (Nat.succ_pos n) h1; omega
    · exact prime_not_dvd_factorial hp n (by omega) h2

lemma prime_dvd_choose_self {p k : ℕ} (hp : Nat.Prime p) (hk0 : k ≠ 0) (hkp : k < p) :
    p ∣ p.choose k := by
  have hmul := Nat.choose_mul_factorial_mul_factorial (le_of_lt hkp)
  have hpfac : p ∣ p.factorial := by
    rw [← Nat.mul_factorial_pred hp.ne_zero]; exact dvd_mul_right p _
  rw [← hmul] at hpfac
  rcases hp.dvd_mul.mp hpfac with h1 | h2
  · rcases hp.dvd_mul.mp h1 with hc | hk
    · exact hc
    · exact absurd hk (prime_not_dvd_factorial hp k hkp)
  · exact absurd h2 (prime_not_dvd_factorial hp (p - k) (by omega))

omit p [Fact p.Prime] [CharP K p] in
lemma card_cast_zero : (Fintype.card K : K) = 0 := by
  have h1 : ∑ x : K, (x + 1) = ∑ x : K, x :=
    Fintype.sum_equiv (Equiv.addRight (1 : K)) _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
  exact add_left_cancel (h1.trans (add_zero _).symm)

omit p [Fact p.Prime] [CharP K p] in
lemma pderiv_X_pow_card (i j : Fin 3) :
    pderiv i ((X j : Poly3 K) ^ Fintype.card K) = 0 := by
  rw [pderiv_pow, ← map_natCast (C (σ := Fin 3)), card_cast_zero (K := K)]
  simp

omit p [Fact p.Prime] [CharP K p] in
lemma pderiv_Mvec :
    (pderiv 0 (Mvec K 0) = 0) ∧
    (pderiv 1 (Mvec K 0) = X 2 ^ Fintype.card K) ∧
    (pderiv 2 (Mvec K 0) = -(X 1 ^ Fintype.card K)) ∧
    (pderiv 0 (Mvec K 1) = -(X 2 ^ Fintype.card K)) ∧
    (pderiv 1 (Mvec K 1) = 0) ∧
    (pderiv 2 (Mvec K 1) = X 0 ^ Fintype.card K) ∧
    (pderiv 0 (Mvec K 2) = X 1 ^ Fintype.card K) ∧
    (pderiv 1 (Mvec K 2) = -(X 0 ^ Fintype.card K)) ∧
    (pderiv 2 (Mvec K 2) = 0) := by
  have hq : ∀ i j : Fin 3, pderiv i ((X j : Poly3 K) ^ Fintype.card K) = 0 :=
    pderiv_X_pow_card (K := K)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Mvec, pderiv_X, hq]

lemma finsupp_degree_fin3 (d : Fin 3 →₀ ℕ) : d.degree = d 0 + d 1 + d 2 := by
  rw [← Fin.sum_univ_three]
  change ∑ i ∈ d.support, d i = ∑ i : Fin 3, d i
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  exact Finsupp.notMem_support_iff.mp hi

lemma finsupp_weight_one_eq_degree {σ : Type*} (d : σ →₀ ℕ) :
    Finsupp.weight (1 : σ → ℕ) d = d.degree := by
  change (d.sum fun i a => a • (1 : σ → ℕ) i) = ∑ i ∈ d.support, d i
  simp [Finsupp.sum]

omit [Fintype K] p [Fact p.Prime] [CharP K p] in
/-- Euler's identity for homogeneous polynomials in 3 variables. -/
lemma euler_homog {P : Poly3 K} {N : ℕ} (hP : P.IsHomogeneous N) :
    X 0 * pderiv 0 P + X 1 * pderiv 1 P + X 2 * pderiv 2 P = C (N : K) * P := by
  have hsum : ∑ i : Fin 3, X i * pderiv i P = C (N : K) * P := by
    rw [P.as_sum]
    simp only [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    have hdeg : d 0 + d 1 + d 2 = N := by
      have h1 : d.degree = N := by
        by_contra hne
        exact (MvPolynomial.mem_support_iff.mp hd) (hP.coeff_eq_zero hne)
      rw [← finsupp_degree_fin3]
      exact h1
    have hterm : ∀ i : Fin 3,
        X i * pderiv i (monomial d (P.coeff d)) = C (d i : K) * monomial d (P.coeff d) := by
      intro i
      rw [pderiv_monomial]
      by_cases hdi : d i = 0
      · simp [hdi]
      · have hX : (X i : Poly3 K) = monomial (Finsupp.single i 1) 1 := rfl
        have hadd : Finsupp.single i 1 + (d - Finsupp.single i 1) = d := by
          ext j; by_cases hji : j = i
          · subst hji; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · simp [Ne.symm hji]
        rw [hX, monomial_mul, C_mul_monomial, one_mul, hadd]
        congr 1; ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_mul, Fin.sum_univ_three,
      ← map_add, ← map_add, ← Nat.cast_add, ← Nat.cast_add, hdeg]
  simpa [Fin.sum_univ_three, add_assoc] using hsum

omit p [Fact p.Prime] [CharP K p] in
lemma Mvec_ne_zero : Mvec K 0 ≠ 0 ∧ Mvec K 1 ≠ 0 ∧ Mvec K 2 ≠ 0 := by
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hM : ∀ a b : Fin 3, (X a * X b ^ Fintype.card K : Poly3 K) =
      monomial (Finsupp.single a 1 + Finsupp.single b (Fintype.card K)) 1 := by
    intro a b
    rw [X_pow_eq_monomial, show (X a : Poly3 K) = monomial (Finsupp.single a 1) 1 from rfl,
      monomial_mul, mul_one]
  have h1 : Mvec K 0 ≠ 0 := by
    intro h0
    let e : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 (Fintype.card K)
    have hc := congrArg (fun f : Poly3 K => f.coeff e) h0
    have hMe : Mvec K 0 = monomial e 1 - monomial (Finsupp.single 2 1 + Finsupp.single 1 (Fintype.card K)) 1 := by
      dsimp only [Mvec]; rw [hM 1 2, hM 2 1]
    rw [hMe, coeff_sub, coeff_monomial, coeff_monomial, coeff_zero] at hc
    have hne : Finsupp.single (2 : Fin 3) 1 + Finsupp.single 1 (Fintype.card K) ≠ e := by
      intro heq
      have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
      simp [e] at this; omega
    rw [if_pos rfl, if_neg hne, sub_zero] at hc
    exact one_ne_zero hc
  have h2 : Mvec K 1 ≠ 0 := by
    intro h0
    let e : Fin 3 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 0 (Fintype.card K)
    have hc := congrArg (fun f : Poly3 K => f.coeff e) h0
    have hMe : Mvec K 1 = monomial e 1 - monomial (Finsupp.single 0 1 + Finsupp.single 2 (Fintype.card K)) 1 := by
      dsimp only [Mvec]; rw [hM 2 0, hM 0 2]
    rw [hMe, coeff_sub, coeff_monomial, coeff_monomial, coeff_zero] at hc
    have hne : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 (Fintype.card K) ≠ e := by
      intro heq
      have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq
      simp [e] at this; omega
    rw [if_pos rfl, if_neg hne, sub_zero] at hc
    exact one_ne_zero hc
  have h3 : Mvec K 2 ≠ 0 := by
    intro h0
    let e : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 (Fintype.card K)
    have hc := congrArg (fun f : Poly3 K => f.coeff e) h0
    have hMe : Mvec K 2 = monomial e 1 - monomial (Finsupp.single 1 1 + Finsupp.single 0 (Fintype.card K)) 1 := by
      dsimp only [Mvec]; rw [hM 0 1, hM 1 0]
    rw [hMe, coeff_sub, coeff_monomial, coeff_monomial, coeff_zero] at hc
    have hne : Finsupp.single (1 : Fin 3) 1 + Finsupp.single 0 (Fintype.card K) ≠ e := by
      intro heq
      have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
      simp [e] at this; omega
    rw [if_pos rfl, if_neg hne, sub_zero] at hc
    exact one_ne_zero hc
  exact ⟨h1, h2, h3⟩

/-- Linear shift automorphism `X 2 ↦ X 2 + C c * X 1`. -/
def shiftX2 (c : K) : Poly3 K →+* Poly3 K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => X 0
    | ⟨1, _⟩ => X 1
    | ⟨2, _⟩ => X 2 + C c * X 1

omit [Fintype K] p [Fact p.Prime] [CharP K p] in
lemma shiftX2_comp_neg (c : K) (f : Poly3 K) : shiftX2 (-c) (shiftX2 c f) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [shiftX2]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    have hX : shiftX2 (-c) (shiftX2 c (X i)) = X i := by
      fin_cases i <;> simp [shiftX2]
    rw [map_mul, map_mul, hf, hX]

/-- Substitution `X 2 ↦ C c * X 1` has kernel precisely `(X 2 - C c * X 1)`. -/
def evalX2Linear (c : K) : Poly3 K →+* Poly3 K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => X 0
    | ⟨1, _⟩ => X 1
    | ⟨2, _⟩ => C c * X 1

omit [Fintype K] p [Fact p.Prime] [CharP K p] in
lemma evalX2Linear_eq_killVar_shift (c : K) (f : Poly3 K) :
    evalX2Linear c f = killVar 2 (shiftX2 c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [evalX2Linear, shiftX2, killVar]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    have hX : evalX2Linear c (X i) = killVar 2 (shiftX2 c (X i)) := by
      fin_cases i <;> simp [evalX2Linear, shiftX2, killVar]
    rw [map_mul, map_mul, map_mul, hf, hX]

omit [Fintype K] p [Fact p.Prime] [CharP K p] in
lemma evalX2Linear_eq_zero_iff_dvd (c : K) (f : Poly3 K) :
    evalX2Linear c f = 0 ↔ (X 2 - C c * X 1 : Poly3 K) ∣ f := by
  constructor
  · intro h
    rw [evalX2Linear_eq_killVar_shift, killVar_eq_zero_iff_dvd] at h
    rcases h with ⟨g, hg⟩
    refine ⟨shiftX2 (-c) g, ?_⟩
    have h1 := congrArg (shiftX2 (-c)) hg
    rw [shiftX2_comp_neg, map_mul] at h1
    rw [h1]
    simp only [shiftX2, eval₂Hom_X', map_neg]
    ring
  · rintro ⟨g, rfl⟩
    rw [map_mul]
    simp [evalX2Linear]

/-- Factorization of `Mvec 0 = X 1 * X 2^q - X 2 * X 1^q` into linear forms over `K = F_q`. -/
lemma prod_linear_eq_Mvec0 :
    X 1 * (∏ c : K, (X 2 - C c * X 1 : Poly3 K)) = Mvec K 0 := by
  let q := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  -- Show `∏ c : K, (X 2 - C c * X 1) = X 2 ^ q - X 1 ^ (q - 1) * X 2`
  have hprod : (∏ c : K, (X 2 - C c * X 1 : Poly3 K)) = X 2 ^ q - X 1 ^ (q - 1) * X 2 := by
    let D : Poly3 K := (∏ c : K, (X 2 - C c * X 1 : Poly3 K)) - (X 2 ^ q - X 1 ^ (q - 1) * X 2)
    -- Both terms have `X 2 ^ q` coefficient `1`, so `D.degreeOf 2 < q`!
    -- Even better: evaluate `D` in `Polynomial (Poly3 K)` via `finSuccEquiv` on variable `2`?
    -- Directly: `X 2 ∣ D`, write `D = X 2 * G` with `G.degreeOf 0 = 0`, `G.degreeOf 1 < q`, `G.degreeOf 2 < q`!
    have hX2_dvd_prod : (X 2 : Poly3 K) ∣ ∏ c : K, (X 2 - C c * X 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : K))]
      simp
    have hG_eq : ∏ c : K, (X 2 - C c * X 1 : Poly3 K) =
        X 2 * ∏ c ∈ Finset.univ.erase (0 : K), (X 2 - C c * X 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : K))]; simp
    have hR_eq : (X 2 ^ q - X 1 ^ (q - 1) * X 2 : Poly3 K) =
        X 2 * (X 2 ^ (q - 1) - X 1 ^ (q - 1)) := by
      have hq1 : q = (q - 1) + 1 := by omega
      have hX2q : (X 2 : Poly3 K) ^ q = X 2 ^ (q - 1) * X 2 := by conv_lhs => rw [hq1, pow_succ]
      rw [hX2q]; ring
    rw [hG_eq, hR_eq]
    congr 1
    let G : Poly3 K := (∏ c ∈ Finset.univ.erase (0 : K), (X 2 - C c * X 1)) -
        (X 2 ^ (q - 1) - X 1 ^ (q - 1))
    suffices hG0 : G = 0 by exact sub_eq_zero.mp hG0
    -- Every term of `G` has `totalDegree ≤ q - 1 < q`, hence `degreeOf i G < q` for all `i : Fin 3`!
    have hG_deg : ∀ i : Fin 3, G.degreeOf i < q := by
      have hP_tot : (∏ c ∈ Finset.univ.erase (0 : K), (X 2 - C c * X 1 : Poly3 K)).totalDegree ≤ q - 1 := by
        have h1 := MvPolynomial.totalDegree_finsetProd (Finset.univ.erase (0 : K))
          (fun c : K => (X 2 - C c * X 1 : Poly3 K))
        have h2 : ∀ c ∈ Finset.univ.erase (0 : K), (X 2 - C c * X 1 : Poly3 K).totalDegree ≤ 1 := by
          intro c _
          rw [sub_eq_add_neg, show -(C c * X 1 : Poly3 K) = C (-c) * X 1 by simp]
          apply (MvPolynomial.totalDegree_add _ _).trans
          rw [max_le_iff]
          refine ⟨by simp [MvPolynomial.totalDegree_X], ?_⟩
          exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
        calc (∏ c ∈ Finset.univ.erase (0 : K), (X 2 - C c * X 1 : Poly3 K)).totalDegree
            ≤ ∑ c ∈ Finset.univ.erase (0 : K), (X 2 - C c * X 1 : Poly3 K).totalDegree := h1
          _ ≤ ∑ _c ∈ Finset.univ.erase (0 : K), 1 := Finset.sum_le_sum h2
          _ = q - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ _), q]
      have hR_tot : (X 2 ^ (q - 1) - X 1 ^ (q - 1) : Poly3 K).totalDegree ≤ q - 1 := by
        rw [sub_eq_add_neg, show -(X 1 ^ (q - 1) : Poly3 K) = C (-1) * X 1 ^ (q - 1) by simp]
        apply (MvPolynomial.totalDegree_add _ _).trans
        rw [max_le_iff]
        exact ⟨(MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X]),
          (MvPolynomial.totalDegree_mul _ _).trans (by
            rw [MvPolynomial.totalDegree_C, zero_add]
            exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X]))⟩
      have hG_tot : G.totalDegree ≤ q - 1 := by
        dsimp only [G]
        rw [sub_eq_add_neg, show -(X 2 ^ (q - 1) - X 1 ^ (q - 1) : Poly3 K) = C (-1) * (X 2 ^ (q - 1) - X 1 ^ (q - 1)) by simp]
        exact (MvPolynomial.totalDegree_add _ _).trans (max_le hP_tot
          ((MvPolynomial.totalDegree_mul _ _).trans (by simp [hR_tot])))
      intro i
      have := MvPolynomial.degreeOf_le_totalDegree G i
      omega
    have hprod_neg : (∏ c ∈ Finset.univ.erase (0 : K), (-c)) = -1 := by
      let U : Polynomial K := (∏ c ∈ Finset.univ.erase (0 : K), (Polynomial.X - Polynomial.C c)) -
          (Polynomial.X ^ (q - 1) - 1)
      have hU_deg : U.natDegree < q - 1 := by
        have hmon1 : (∏ c ∈ Finset.univ.erase (0 : K), (Polynomial.X - Polynomial.C c)).Monic :=
          Polynomial.monic_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_sub_C c)
        have hdeg1 : (∏ c ∈ Finset.univ.erase (0 : K), (Polynomial.X - Polynomial.C c)).natDegree = q - 1 := by
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_sub_C c)]
          simp [Finset.card_erase_of_mem (Finset.mem_univ _), q]
        have hmon2 : (Polynomial.X ^ (q - 1) - 1 : Polynomial K).Monic :=
          Polynomial.monic_X_pow_sub (by simp [show 0 < q - 1 by omega])
        have hdeg2 : (Polynomial.X ^ (q - 1) - 1 : Polynomial K).natDegree = q - 1 := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
          · simp
          · simp; omega
        by_cases hU0 : U = 0
        · rw [hU0, Polynomial.natDegree_zero]; omega
        · have hle : U.natDegree ≤ q - 1 :=
            (Polynomial.natDegree_sub_le _ _).trans (max_le (le_of_eq hdeg1) (le_of_eq hdeg2))
          have hne : U.natDegree ≠ q - 1 := by
            intro heq
            have hc1 : (∏ c ∈ Finset.univ.erase (0 : K), (Polynomial.X - Polynomial.C c)).coeff (q - 1) = 1 := by
              rw [← hdeg1]; exact hmon1.coeff_natDegree
            have hc2 : (Polynomial.X ^ (q - 1) - 1 : Polynomial K).coeff (q - 1) = 1 := by
              have := hmon2.coeff_natDegree
              rwa [hdeg2] at this
            have hlc : U.coeff (q - 1) = 0 := by
              rw [Polynomial.coeff_sub, hc1, hc2, sub_self]
            have hlc' : U.coeff U.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hU0
            rw [heq] at hlc'; exact hlc' hlc
          omega
      have hU0 : U = 0 := by
        by_contra hUne
        have hroots : ∀ a ∈ Finset.univ.erase (0 : K), a ∈ U.roots := by
          intro a ha
          have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
          rw [Polynomial.mem_roots hUne, Polynomial.IsRoot.def]
          simp only [U, Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_X,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_one]
          rw [Finset.prod_eq_zero ha (sub_self a), FiniteField.pow_card_sub_one_eq_one a ha0, sub_self, sub_zero]
        have hsub : (Finset.univ.erase (0 : K)).val ≤ U.roots := by
          rw [Multiset.le_iff_count]
          intro a
          by_cases ha : a ∈ Finset.univ.erase (0 : K)
          · rw [Multiset.count_eq_one_of_mem (Finset.univ.erase (0 : K)).nodup ha]
            exact Nat.succ_le_of_lt (Multiset.count_pos.mpr (hroots a ha))
          · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le _
        have hcard := Multiset.card_le_card hsub
        have hcr := Polynomial.card_roots' U
        simp only [Finset.card_val, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard
        omega
      have h0 := congrArg (Polynomial.eval 0) hU0
      simp only [U, Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_zero, zero_sub,
        zero_pow (by omega : q - 1 ≠ 0)] at h0
      linear_combination h0
    apply mvpoly_eq_zero_of_eval_eq_zero G hG_deg
    intro x
    simp only [G, map_sub, map_prod, map_mul, map_pow, eval_X, eval_C]
    by_cases hx1 : x 1 = 0
    · simp [hx1, zero_pow (by omega : q - 1 ≠ 0), Finset.card_erase_of_mem (Finset.mem_univ _), q]
    · by_cases hx2 : x 2 = 0
      · simp only [hx2, zero_sub, zero_pow (by omega : q - 1 ≠ 0)]
        have hmul : (∏ c ∈ Finset.univ.erase (0 : K), -(c * x 1)) =
            (∏ c ∈ Finset.univ.erase (0 : K), (-c)) * x 1 ^ (q - 1) := by
          have : ∀ c : K, -(c * x 1) = (-c) * x 1 := fun c => by ring
          simp only [this, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, q]
        rw [hmul, hprod_neg]; ring
      · have hrat : x 2 / x 1 ∈ Finset.univ.erase (0 : K) :=
          Finset.mem_erase.mpr ⟨div_ne_zero hx2 hx1, Finset.mem_univ _⟩
        rw [Finset.prod_eq_zero hrat (by rw [div_mul_cancel₀ _ hx1, sub_self]),
          FiniteField.pow_card_sub_one_eq_one (x 2) hx2,
          FiniteField.pow_card_sub_one_eq_one (x 1) hx1, sub_self, sub_zero]
  rw [hprod]
  have hq1 : q = (q - 1) + 1 := by omega
  change X 1 * (X 2 ^ q - X 1 ^ (q - 1) * X 2) = X 1 * X 2 ^ q - X 2 * X 1 ^ q
  have hX1q : (X 1 : Poly3 K) ^ q = X 1 ^ (q - 1) * X 1 := by conv_lhs => rw [hq1, pow_succ]
  rw [hX1q]; ring

omit p [Fact p.Prime] [CharP K p] in
/-- **UFD-Free Gradient Syzygy Theorem (Layer 4):**
Any triple `V` orthogonal to both `X` and `X^{[q]}` is a polynomial multiple of `Mvec = X × X^{[q]}`. -/
theorem syzygy_of_orthog_X_Y (V : Fin 3 → Poly3 K)
    (hX : X 0 * V 0 + X 1 * V 1 + X 2 * V 2 = 0)
    (hY : X 0 ^ Fintype.card K * V 0 + X 1 ^ Fintype.card K * V 1 + X 2 ^ Fintype.card K * V 2 = 0) :
    ∃ Q : Poly3 K, ∀ j : Fin 3, V j = Q * Mvec K j := by
  have h01 : Mvec K 0 * V 1 = Mvec K 1 * V 0 := by
    simp only [Mvec]
    linear_combination X 2 ^ Fintype.card K * hX - X 2 * hY
  have h02 : Mvec K 0 * V 2 = Mvec K 2 * V 0 := by
    simp only [Mvec]
    linear_combination -(X 1 ^ Fintype.card K) * hX + X 1 * hY
  -- Step 1: For every `c : K`, `evalX2Linear c (V 0) = 0`!
  have hlin_zero : ∀ c : K, evalX2Linear c (V 0) = 0 := by
    intro c
    have h1 := congrArg (evalX2Linear c) h02
    have hM0 : evalX2Linear c (Mvec K 0) = 0 := by
      dsimp only [Mvec]
      rw [map_sub, map_mul, map_mul, map_pow, map_pow]
      simp only [evalX2Linear, eval₂Hom_X', mul_pow, ← map_pow, FiniteField.pow_card]
      ring
    have hM2 : evalX2Linear c (Mvec K 2) = Mvec K 2 := by
      dsimp only [Mvec]
      rw [map_sub, map_mul, map_mul, map_pow, map_pow]
      simp only [evalX2Linear, eval₂Hom_X']
    rw [map_mul, map_mul, hM0, zero_mul, hM2] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left Mvec_ne_zero.2.2
  -- Step 2: By Finset induction, `(∏ c ∈ S, (X 2 - C c * X 1)) ∣ V 0` for every `S : Finset K`!
  have hprod_dvd : ∀ S : Finset K, (∏ c ∈ S, (X 2 - C c * X 1 : Poly3 K)) ∣ V 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a t ha iht =>
      rcases iht with ⟨R, hR⟩
      have hzero := hlin_zero a
      rw [hR, map_mul, map_prod] at hzero
      have hfac_ne : (∏ c ∈ t, evalX2Linear a (X 2 - C c * X 1 : Poly3 K)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro c hc
        have hac : a - c ≠ 0 := sub_ne_zero.mpr (fun h => ha (h ▸ hc))
        have heq : evalX2Linear a (X 2 - C c * X 1 : Poly3 K) = C (a - c) * X 1 := by
          simp only [map_sub, map_mul, evalX2Linear, eval₂Hom_X', eval₂Hom_C]; ring
        rw [heq]
        exact mul_ne_zero (by rw [ne_eq, MvPolynomial.C_eq_zero]; exact hac) (MvPolynomial.X_ne_zero 1)
      have hR0 : evalX2Linear a R = 0 := (mul_eq_zero.mp hzero).resolve_left hfac_ne
      obtain ⟨R', hR'⟩ := (evalX2Linear_eq_zero_iff_dvd a R).mp hR0
      refine ⟨R', ?_⟩
      rw [Finset.prod_insert ha, hR, hR']; ring
  obtain ⟨R₁, hR₁⟩ := hprod_dvd Finset.univ
  -- Step 3: `killVar 1 (V 0) = 0`, hence `X 1 ∣ R₁`!
  have hX1_dvd : (X 1 : Poly3 K) ∣ R₁ := by
    have hk0 : killVar 1 (V 0) = 0 := by
      have h1 := congrArg (killVar (K := K) 1) h01
      have hM0 : killVar (K := K) 1 (Mvec K 0) = 0 := by
        simp [Mvec, killVar, zero_pow (by have := Fintype.one_lt_card (α := K); omega : Fintype.card K ≠ 0)]
      have hM1 : killVar (K := K) 1 (Mvec K 1) = Mvec K 1 := by
        simp [Mvec, killVar]
      rw [map_mul, map_mul, hM0, zero_mul, hM1] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left Mvec_ne_zero.2.1
    rw [hR₁, map_mul, map_prod] at hk0
    have hprod_ne : (∏ c : K, killVar (K := K) 1 (X 2 - C c * X 1 : Poly3 K)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro c _
      have heq : killVar (K := K) 1 (X 2 - C c * X 1 : Poly3 K) = X 2 := by
        simp [killVar]
      rw [heq]; exact MvPolynomial.X_ne_zero 2
    exact (killVar_eq_zero_iff_dvd 1 R₁).mp ((mul_eq_zero.mp hk0).resolve_left hprod_ne)
  rcases hX1_dvd with ⟨Q, hQ⟩
  have hV0 : V 0 = Q * Mvec K 0 := by
    rw [← prod_linear_eq_Mvec0, hR₁, hQ]; ring
  refine ⟨Q, ?_⟩
  intro j
  fin_cases j
  · exact hV0
  · apply mul_left_cancel₀ Mvec_ne_zero.1
    calc Mvec K 0 * V 1 = Mvec K 1 * V 0 := h01
      _ = Mvec K 0 * (Q * Mvec K 1) := by rw [hV0]; ring
  · apply mul_left_cancel₀ Mvec_ne_zero.1
    calc Mvec K 0 * V 2 = Mvec K 2 * V 0 := h02
      _ = Mvec K 0 * (Q * Mvec K 2) := by rw [hV0]; ring

omit [Fintype K] p [Fact p.Prime] [CharP K p] in
/-- Helper: homogeneity of a quotient when `f = Q * g` with `g ≠ 0` homogeneous. -/
lemma isHomogeneous_of_mul {f Q g : Poly3 K} {m n : ℕ}
    (hf : f.IsHomogeneous (m + n)) (hg : g.IsHomogeneous n) (hg0 : g ≠ 0) (heq : f = Q * g) :
    Q.IsHomogeneous m := by
  intro d hd
  rw [finsupp_weight_one_eq_degree]
  by_contra hne
  have hQne : Q ≠ 0 := fun h0 => by subst h0; simp at hd
  let allDegs := Q.support.image Finsupp.degree
  have hall_ne : allDegs.Nonempty := (MvPolynomial.support_nonempty.mpr hQne).image _
  let kmax := allDegs.max' hall_ne
  let kmin := allDegs.min' hall_ne
  have hcontra_comp : ∀ k : ℕ, k ≠ m →
      (Q.homogeneousComponent k ≠ 0) →
      ((∀ s ∈ Q.support, s.degree ≤ k) ∨ (∀ s ∈ Q.support, k ≤ s.degree)) → False := by
    intro k hkm hk_ne hside
    have hprod_ne : Q.homogeneousComponent k * g ≠ 0 := mul_ne_zero hk_ne hg0
    obtain ⟨t, ht⟩ := MvPolynomial.support_nonempty.mpr hprod_ne
    have ht_deg : t.degree = k + n := by
      have hhom : (Q.homogeneousComponent k * g).IsHomogeneous (k + n) :=
        (MvPolynomial.homogeneousComponent_isHomogeneous k Q).mul hg
      by_contra htne
      exact (MvPolynomial.mem_support_iff.mp ht) (hhom.coeff_eq_zero htne)
    have hcf : f.coeff t = (Q.homogeneousComponent k * g).coeff t := by
      rw [heq, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      apply Finset.sum_congr rfl
      rintro ⟨a, b⟩ hab
      have hsum_deg : a.degree + b.degree = k + n := by
        rw [← map_add Finsupp.degree, Finset.mem_antidiagonal.mp hab, ht_deg]
      by_cases hb : b ∈ g.support
      · have hbd : b.degree = n := by
          by_contra hbn; exact (MvPolynomial.mem_support_iff.mp hb) (hg.coeff_eq_zero hbn)
        have had : a.degree = k := by omega
        rw [MvPolynomial.coeff_homogeneousComponent, if_pos had]
      · simp [MvPolynomial.notMem_support_iff.mp hb]
    have hft0 : f.coeff t = 0 := hf.coeff_eq_zero (by omega)
    rw [hft0] at hcf
    exact (MvPolynomial.mem_support_iff.mp ht) hcf.symm
  have hd_mem : d.degree ∈ allDegs := Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr hd)
  by_cases hgt : m < kmax
  · have hk_mem := Finset.max'_mem allDegs hall_ne
    obtain ⟨s, hs, hsk⟩ := Finset.mem_image.mp hk_mem
    have hne_comp : Q.homogeneousComponent kmax ≠ 0 := by
      intro h0
      have := congrArg (fun r : Poly3 K => r.coeff s) h0
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos hsk, coeff_zero] at this
      exact (MvPolynomial.mem_support_iff.mp hs) this
    exact hcontra_comp kmax (by omega)
      hne_comp (Or.inl (fun s' hs' => Finset.le_max' allDegs _ (Finset.mem_image_of_mem _ hs')))
  · have hlt : kmin < m := by
      have h1 : kmin ≤ d.degree := Finset.min'_le allDegs _ hd_mem
      have h2 : d.degree ≤ kmax := Finset.le_max' allDegs _ hd_mem
      omega
    have hk_mem := Finset.min'_mem allDegs hall_ne
    obtain ⟨s, hs, hsk⟩ := Finset.mem_image.mp hk_mem
    have hne_comp : Q.homogeneousComponent kmin ≠ 0 := by
      intro h0
      have := congrArg (fun r : Poly3 K => r.coeff s) h0
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos hsk, coeff_zero] at this
      exact (MvPolynomial.mem_support_iff.mp hs) this
    exact hcontra_comp kmin (by omega)
      hne_comp (Or.inr (fun s' hs' => Finset.min'_le allDegs _ (Finset.mem_image_of_mem _ hs')))

/-! ### Directional Derivatives, Mixed Partials & Exponent Residue Homogeneity (Layer 5) -/

/-- Directional derivative `dirDeriv v f = ∑ i, C (v i) * pderiv i f`. -/
def dirDeriv (v : Vec3 K) : Poly3 K →ₗ[K] Poly3 K :=
  ∑ i : Fin 3, v i • (pderiv i).toLinearMap

omit [Fintype K] p [Fact p.Prime] [CharP K p] in
lemma dirDeriv_apply (v : Vec3 K) (f : Poly3 K) :
    dirDeriv v f = C (v 0) * pderiv 0 f + C (v 1) * pderiv 1 f + C (v 2) * pderiv 2 f := by
  simp [dirDeriv, Fin.sum_univ_three, smul_eq_C_mul, add_assoc]

omit [Fintype K] p [Fact p.Prime] [CharP K p] in
lemma dirDeriv_mul (v : Vec3 K) (f g : Poly3 K) :
    dirDeriv v (f * g) = dirDeriv v f * g + f * dirDeriv v g := by
  simp only [dirDeriv_apply, pderiv_mul]; ring

omit [Fintype K] p [Fact p.Prime] [CharP K p] in
lemma dirDeriv_iter_mul_of_const {v : Vec3 K} {f g : Poly3 K} (hg : dirDeriv v g = 0) :
    ∀ k : ℕ, (dirDeriv v)^[k] (f * g) = ((dirDeriv v)^[k] f) * g
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dirDeriv_iter_mul_of_const hg k,
      dirDeriv_mul, hg, mul_zero, add_zero]

omit [Fintype K] p [Fact p.Prime] [CharP K p] in
lemma pderiv_comm (i j : Fin 3) (f : Poly3 K) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    simp only [pderiv_monomial]
    by_cases hij : i = j
    · subst hij; rfl
    · by_cases hdi : d i = 0 <;> by_cases hdj : d j = 0
      · simp [hdi, hdj]
      · simp [hdi, Finsupp.tsub_apply, hij, Ne.symm hij]
      · simp [hdj, Finsupp.tsub_apply, hij, Ne.symm hij]
      · have heq : d - Finsupp.single j 1 - Finsupp.single i 1 =
            d - Finsupp.single i 1 - Finsupp.single j 1 := by
          ext k; simp only [Finsupp.tsub_apply]; omega
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij),
          Nat.sub_zero, heq]
        congr 1; ring
  | add f g hf hg => simp [hf, hg]

omit [Fintype K] p [Fact p.Prime] [CharP K p] in
lemma pderiv_iter_monomial (i : Fin 3) (d : Fin 3 →₀ ℕ) (a : K) :
    ∀ k : ℕ, (pderiv i)^[k] (monomial d a) =
      monomial (d - Finsupp.single i k) (a * ((d i).descFactorial k : K))
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', pderiv_iter_monomial i d a k, pderiv_monomial]
    by_cases hle : k < d i
    · have hsub : (d - Finsupp.single i k) i = d i - k := by simp
      have hsub2 : d - Finsupp.single i k - Finsupp.single i 1 = d - Finsupp.single i (k + 1) := by
        ext j; by_cases hji : j = i
        · subst hji; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [Ne.symm hji]
      rw [hsub, hsub2, Nat.descFactorial_succ, Nat.cast_mul]
      congr 1; ring
    · have hsub : (d - Finsupp.single i k) i = 0 := by simp; omega
      have hdesc : (d i).descFactorial (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [hsub, hdesc]; simp

omit [Fintype K] in
lemma pderiv_iter_char_eq_zero (i : Fin 3) (f : Poly3 K) : (pderiv i)^[p] f = 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [pderiv_iter_monomial]
    have hdvd : p ∣ (d i).descFactorial p := by
      have h1 : p.factorial ∣ (d i).descFactorial p := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_right _ _
      exact dvd_trans (Nat.dvd_factorial (Fact.out : p.Prime).pos (le_refl p)) h1
    have h0 : (((d i).descFactorial p : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr hdvd
    simp [h0]
  | add f g hf hg =>
    have hlin : ∀ k : ℕ, (pderiv i)^[k] (f + g) = (pderiv i)^[k] f + (pderiv i)^[k] g := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_add]
    rw [hlin p, hf, hg, add_zero]

omit [Fintype K] p [Fact p.Prime] [CharP K p] in
/-- Explicit expansion of `(dirDeriv v)^[k]` in terms of `pderiv 0^[a] (pderiv 1^[b] (pderiv 2^[c] f))`. -/
lemma dirDeriv_iter_expand (v : Vec3 K) (f : Poly3 K) :
    ∀ k : ℕ, (dirDeriv v)^[k] f =
      ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k - a + 1),
        C ((k.choose a * (k - a).choose b : ℕ) : K) *
        C (v 0 ^ a * v 1 ^ b * v 2 ^ (k - a - b)) *
        (pderiv 0)^[a] ((pderiv 1)^[b] ((pderiv 2)^[k - a - b] f)) := by
  have hcomm_iter : ∀ (A B : Poly3 K →ₗ[K] Poly3 K),
      (∀ x, A (B x) = B (A x)) →
      ∀ (k : ℕ) (x : Poly3 K),
        (A + B)^[k] x = ∑ i ∈ Finset.range (k + 1), (k.choose i : K) • (A^[i] (B^[k - i] x)) := by
    intro A B hAB k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have hB_A : ∀ m y, B (A^[m] y) = A^[m] (B y) := by
        intro m; induction m with
        | zero => intro y; rfl
        | succ m ihm =>
          intro y
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hAB, ihm]
      rw [Function.iterate_succ_apply', ih x, LinearMap.add_apply, map_sum, map_sum]
      simp only [map_smul]
      have h1 : (∑ i ∈ Finset.range (k + 1), (k.choose i : K) • A (A^[i] (B^[k - i] x))) =
          ∑ i ∈ Finset.range (k + 1), (k.choose i : K) • (A^[i + 1] (B^[k - i] x)) := by
        apply Finset.sum_congr rfl; intro i _; rw [Function.iterate_succ_apply' A]
      have h2 : (∑ i ∈ Finset.range (k + 1), (k.choose i : K) • B (A^[i] (B^[k - i] x))) =
          ∑ i ∈ Finset.range (k + 1), (k.choose i : K) • (A^[i] (B^[k + 1 - i] x)) := by
        apply Finset.sum_congr rfl; intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [hB_A, show k + 1 - i = (k - i) + 1 by omega, Function.iterate_succ_apply' B]
      rw [h1, h2, Finset.sum_range_succ (fun i => (k.choose i : K) • A^[i + 1] (B^[k - i] x)),
        Finset.sum_range_succ' (fun i => (k.choose i : K) • A^[i] (B^[k + 1 - i] x)),
        Finset.sum_range_succ' (fun i => ((k + 1).choose i : K) • A^[i] (B^[k + 1 - i] x)),
        Finset.sum_range_succ (fun i => ((k + 1).choose (i + 1) : K) • A^[i + 1] (B^[k + 1 - (i + 1)] x))]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.choose_succ_succ,
        Nat.cast_add, add_smul, Finset.sum_add_distrib, show ∀ i, k + 1 - (i + 1) = k - i from fun i => by omega]
      abel
  have hsmul_iter : ∀ (c : K) (T : Poly3 K →ₗ[K] Poly3 K) (m : ℕ) (x : Poly3 K),
      (c • T)^[m] x = C (c ^ m) * T^[m] x := by
    intro c T m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' T, ih x, LinearMap.smul_apply, smul_eq_C_mul]
      have hTmul : ∀ (a : K) y, T (C a * y) = C a * T y := by
        intro a y; rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
      rw [hTmul, ← mul_assoc, ← map_mul, pow_succ']
  let T0 : Poly3 K →ₗ[K] Poly3 K := v 0 • (pderiv 0).toLinearMap
  let T1 : Poly3 K →ₗ[K] Poly3 K := v 1 • (pderiv 1).toLinearMap
  let T2 : Poly3 K →ₗ[K] Poly3 K := v 2 • (pderiv 2).toLinearMap
  have hdir : dirDeriv v = T0 + (T1 + T2) := by
    apply LinearMap.ext; intro x
    simp only [dirDeriv_apply, LinearMap.add_apply, T0, T1, T2, LinearMap.smul_apply,
      Derivation.coeFn_coe, smul_eq_C_mul]; ring
  have hT_comm : ∀ (i j : Fin 3) (x : Poly3 K),
      (v i • (pderiv i).toLinearMap) ((v j • (pderiv j).toLinearMap) x) =
      (v j • (pderiv j).toLinearMap) ((v i • (pderiv i).toLinearMap) x) := by
    intro i j x
    simp only [LinearMap.smul_apply, Derivation.coeFn_coe, smul_eq_C_mul, pderiv_C_mul, pderiv_comm]
    ring
  have hcoe : ∀ (i : Fin 3) (m : ℕ) (y : Poly3 K),
      (⇑(pderiv i).toLinearMap)^[m] y = (pderiv i)^[m] y := by
    intro i m; induction m with
    | zero => intro _; rfl
    | succ m ih => intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
  have hT0_sum : ∀ (m : ℕ) (s : Finset ℕ) (g : ℕ → Poly3 K),
      (pderiv 0)^[m] (∑ b ∈ s, g b) = ∑ b ∈ s, (pderiv 0)^[m] (g b) := by
    intro m s g
    induction m with
    | zero => rfl
    | succ m' ihm =>
      rw [Function.iterate_succ_apply', ihm, map_sum]
      apply Finset.sum_congr rfl; intro b _; rw [Function.iterate_succ_apply']
  have hT0_C : ∀ (m : ℕ) (c : K) (y : Poly3 K), (pderiv 0)^[m] (C c * y) = C c * (pderiv 0)^[m] y := by
    intro m c y; induction m with
    | zero => rfl
    | succ m' ihm =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm, pderiv_C_mul]
  have hT1_C : ∀ (m : ℕ) (c : K) (y : Poly3 K), (pderiv 1)^[m] (C c * y) = C c * (pderiv 1)^[m] y := by
    intro m c y; induction m with
    | zero => rfl
    | succ m' ihm =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm, pderiv_C_mul]
  intro k
  rw [hdir, hcomm_iter T0 (T1 + T2) (fun x => by
    simp only [LinearMap.add_apply, map_add, T0, T1, T2, hT_comm])]
  apply Finset.sum_congr rfl
  intro a _
  rw [hcomm_iter T1 T2 (fun x => hT_comm 1 2 x), hsmul_iter, hcoe, smul_eq_C_mul]
  rw [hT0_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [hsmul_iter, hsmul_iter, hcoe, hcoe, smul_eq_C_mul, hT1_C, hT0_C, hT0_C, hT0_C]
  simp only [Nat.cast_mul, map_mul]
  ring

omit [Fintype K] in
lemma dirDeriv_iter_char_eq_zero (v : Vec3 K) (f : Poly3 K) : (dirDeriv v)^[p] f = 0 := by
  rw [dirDeriv_iter_expand]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  have hap : a ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hbp : b ≤ p - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  by_cases ha0 : a = 0
  · rw [ha0]
    by_cases hb0 : b = 0
    · rw [hb0, Nat.sub_zero, Nat.sub_zero, Function.iterate_zero_apply, Function.iterate_zero_apply,
        pderiv_iter_char_eq_zero (K := K) (p := p) 2 f, mul_zero]
    · by_cases hbp' : b = p
      · rw [hbp', Nat.sub_zero, Nat.sub_self, Function.iterate_zero_apply, Function.iterate_zero_apply,
          pderiv_iter_char_eq_zero (K := K) (p := p) 1 f, mul_zero]
      · have hdvd : p ∣ p.choose b := prime_dvd_choose_self (Fact.out : Nat.Prime p) hb0 (by omega)
        have h0 : ((p.choose b : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr hdvd
        rw [Nat.sub_zero, Nat.choose_zero_right, one_mul, h0, map_zero, zero_mul, zero_mul]
  · by_cases hap' : a = p
    · have hb0 : b = 0 := by omega
      rw [hap', hb0, Nat.sub_self, Nat.sub_zero, Function.iterate_zero_apply, Function.iterate_zero_apply,
        pderiv_iter_char_eq_zero (K := K) (p := p) 0 f, mul_zero]
    · have hdvd : p ∣ p.choose a := prime_dvd_choose_self (Fact.out : Nat.Prime p) ha0 (by omega)
      have h0 : ((p.choose a : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr hdvd
      rw [Nat.cast_mul, h0, zero_mul, map_zero, zero_mul, zero_mul]

omit p [Fact p.Prime] [CharP K p] in
lemma dirDeriv_v_dot_Mvec (v : Vec3 K) :
    dirDeriv v (C (v 0) * Mvec K 0 + C (v 1) * Mvec K 1 + C (v 2) * Mvec K 2) = 0 := by
  have ⟨h00, h10, h20, h01, h11, h21, h02, h12, h22⟩ := pderiv_Mvec (K := K)
  simp only [dirDeriv_apply, map_add, pderiv_C_mul, h00, h10, h20, h01, h11, h21, h02, h12, h22]
  ring

omit p [Fact p.Prime] [CharP K p] in
lemma v_dot_Mvec_ne_zero {v : Vec3 K} (hv : v ≠ 0) :
    C (v 0) * Mvec K 0 + C (v 1) * Mvec K 1 + C (v 2) * Mvec K 2 ≠ 0 := by
  intro h0
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hM : ∀ a b : Fin 3, (X a * X b ^ Fintype.card K : Poly3 K) =
      monomial (Finsupp.single a 1 + Finsupp.single b (Fintype.card K)) 1 := by
    intro a b
    rw [X_pow_eq_monomial, show (X a : Poly3 K) = monomial (Finsupp.single a 1) 1 from rfl,
      monomial_mul, mul_one]
  apply hv
  ext i
  fin_cases i
  · let e : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 (Fintype.card K)
    have hc := congrArg (fun f : Poly3 K => f.coeff e) h0
    simp only [Mvec, hM, mul_sub, C_mul_monomial, mul_one, coeff_add, coeff_sub, coeff_monomial,
      coeff_zero] at hc
    have hne : ∀ x y : Fin 3, (x ≠ 1 ∨ y ≠ 2) →
        Finsupp.single x 1 + Finsupp.single y (Fintype.card K) ≠ e := by
      intro x y hxy heq
      have h1 := congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
      have h2 := congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq
      have h0' := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
      fin_cases x <;> fin_cases y <;> (simp [e] at h1 h2 h0' hxy; try omega)
    rw [if_pos rfl, if_neg (hne 2 1 (Or.inl (by decide))),
      if_neg (hne 2 0 (Or.inl (by decide))), if_neg (hne 0 2 (Or.inl (by decide))),
      if_neg (hne 0 1 (Or.inl (by decide))), if_neg (hne 1 0 (Or.inr (by decide)))] at hc
    simpa using hc
  · let e : Fin 3 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 0 (Fintype.card K)
    have hc := congrArg (fun f : Poly3 K => f.coeff e) h0
    simp only [Mvec, hM, mul_sub, C_mul_monomial, mul_one, coeff_add, coeff_sub, coeff_monomial,
      coeff_zero] at hc
    have hne : ∀ x y : Fin 3, (x ≠ 2 ∨ y ≠ 0) →
        Finsupp.single x 1 + Finsupp.single y (Fintype.card K) ≠ e := by
      intro x y hxy heq
      have h1 := congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
      have h2 := congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq
      have h0' := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
      fin_cases x <;> fin_cases y <;> (simp [e] at h1 h2 h0' hxy; try omega)
    rw [if_neg (hne 1 2 (Or.inl (by decide))), if_neg (hne 2 1 (Or.inr (by decide))),
      if_pos rfl, if_neg (hne 0 2 (Or.inl (by decide))),
      if_neg (hne 0 1 (Or.inl (by decide))), if_neg (hne 1 0 (Or.inl (by decide)))] at hc
    simpa using hc
  · let e : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 (Fintype.card K)
    have hc := congrArg (fun f : Poly3 K => f.coeff e) h0
    simp only [Mvec, hM, mul_sub, C_mul_monomial, mul_one, coeff_add, coeff_sub, coeff_monomial,
      coeff_zero] at hc
    have hne : ∀ x y : Fin 3, (x ≠ 0 ∨ y ≠ 1) →
        Finsupp.single x 1 + Finsupp.single y (Fintype.card K) ≠ e := by
      intro x y hxy heq
      have h1 := congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
      have h2 := congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq
      have h0' := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
      fin_cases x <;> fin_cases y <;> (simp [e] at h1 h2 h0' hxy; try omega)
    rw [if_neg (hne 1 2 (Or.inl (by decide))), if_neg (hne 2 1 (Or.inl (by decide))),
      if_neg (hne 2 0 (Or.inl (by decide))), if_neg (hne 0 2 (Or.inr (by decide))),
      if_pos rfl, if_neg (hne 1 0 (Or.inl (by decide)))] at hc
    simpa using hc

/-- **Exponent Residue Theorem (Layer 5):**
If `∇P = Q • Mvec` and `Q` is homogeneous of degree `(p - 2) * (q + 1) + D` with `p ∣ D`,
then EVERY monomial `m ∈ Q.support` has `m 0 % p + m 1 % p + m 2 % p = p - 2`! -/
theorem residue_sum_eq_p_sub_two {P Q : Poly3 K} {D : ℕ}
    (hp3 : 3 ≤ p) (hD : p ∣ D)
    (hsyz : ∀ j : Fin 3, pderiv j P = Q * Mvec K j)
    (hQhom : Q.IsHomogeneous ((p - 2) * (Fintype.card K + 1) + D)) :
    ∀ m ∈ Q.support, m 0 % p + m 1 % p + m 2 % p = p - 2 := by
  have hdirQ : ∀ v : Vec3 K, (dirDeriv v)^[p - 1] Q = 0 := by
    intro v
    by_cases hv : v = 0
    · subst hv
      have h0 : dirDeriv (0 : Vec3 K) = 0 := by apply LinearMap.ext; intro f; simp [dirDeriv_apply]
      have hsplit : p - 1 = (p - 2) + 1 := by omega
      rw [hsplit, Function.iterate_succ_apply', h0]; simp
    · have h1 : dirDeriv v P = Q * (C (v 0) * Mvec K 0 + C (v 1) * Mvec K 1 + C (v 2) * Mvec K 2) := by
        rw [dirDeriv_apply, hsyz 0, hsyz 1, hsyz 2]; ring
      have h2 : (dirDeriv v)^[p] P = 0 := dirDeriv_iter_char_eq_zero (K := K) (p := p) v P
      have hsplit : p = (p - 1) + 1 := by omega
      rw [hsplit, Function.iterate_succ_apply, h1,
        dirDeriv_iter_mul_of_const (dirDeriv_v_dot_Mvec (K := K) v)] at h2
      exact (mul_eq_zero.mp h2).resolve_right (v_dot_Mvec_ne_zero hv)
  have hmix : ∀ a b c : ℕ, a + b + c = p - 1 →
      (pderiv 0)^[a] ((pderiv 1)^[b] ((pderiv 2)^[c] Q)) = 0 := by
    intro a b c habc
    ext m
    rw [coeff_zero]
    let F : Poly3 K :=
      ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range (p - 1 - i + 1),
        monomial (Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 (p - 1 - i - j))
          ((( (p - 1).choose i * (p - 1 - i).choose j : ℕ) : K) *
            ((pderiv 0)^[i] ((pderiv 1)^[j] ((pderiv 2)^[p - 1 - i - j] Q))).coeff m)
    have hF_deg : ∀ idx : Fin 3, F.degreeOf idx < Fintype.card K := by
      obtain ⟨e, _, he⟩ := FiniteField.card K p
      have hqp : p ≤ Fintype.card K := by rw [he]; exact Nat.le_self_pow (PNat.ne_zero e) p
      intro idx
      have hle : F.degreeOf idx ≤ p - 1 := by
        rw [MvPolynomial.degreeOf_le_iff]
        intro s hs
        have htot : F.totalDegree ≤ p - 1 := by
          apply (MvPolynomial.totalDegree_finsetSum _ _).trans
          rw [Finset.sup_le_iff]
          intro i hi
          apply (MvPolynomial.totalDegree_finsetSum _ _).trans
          rw [Finset.sup_le_iff]
          intro j hj
          have hi' : i ≤ p - 1 := by have := Finset.mem_range.mp hi; omega
          have hj' : j ≤ p - 1 - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          apply (MvPolynomial.totalDegree_monomial_le _ _).trans
          have hsum_d : ((Finsupp.single (0 : Fin 3) i + Finsupp.single 1 j +
              Finsupp.single 2 (p - 1 - i - j)).sum fun _ => id) =
              (Finsupp.single (0 : Fin 3) i + Finsupp.single 1 j + Finsupp.single 2 (p - 1 - i - j)).degree := rfl
          rw [hsum_d, finsupp_degree_fin3]; simp; omega
        exact (MvPolynomial.monomial_le_degreeOf idx hs).trans
          ((MvPolynomial.degreeOf_le_totalDegree F idx).trans htot)
      omega
    have hF_eval : ∀ v : Vec3 K, MvPolynomial.eval v F = 0 := by
      intro v
      have h1 := congrArg (fun r : Poly3 K => r.coeff m) (hdirQ v)
      rw [dirDeriv_iter_expand, coeff_zero, show p - 1 + 1 = p by omega] at h1
      simp only [coeff_sum, mul_assoc, coeff_C_mul] at h1
      rw [← h1]
      simp only [F, map_sum, eval_monomial]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
      have he0 : ((Finsupp.single (0 : Fin 3) i + Finsupp.single 1 j + Finsupp.single 2 (p - 1 - i - j) : Fin 3 →₀ ℕ) 0) = i := by simp
      have he1 : ((Finsupp.single (0 : Fin 3) i + Finsupp.single 1 j + Finsupp.single 2 (p - 1 - i - j) : Fin 3 →₀ ℕ) 1) = j := by simp
      have he2 : ((Finsupp.single (0 : Fin 3) i + Finsupp.single 1 j + Finsupp.single 2 (p - 1 - i - j) : Fin 3 →₀ ℕ) 2) = p - 1 - i - j := by simp
      rw [he0, he1, he2]
      ring
    have hF0 : F = 0 := mvpoly_eq_zero_of_eval_eq_zero F hF_deg hF_eval
    let target : Fin 3 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c
    have hcoef := congrArg (fun r : Poly3 K => r.coeff target) hF0
    rw [coeff_zero] at hcoef
    simp only [F, coeff_sum, coeff_monomial] at hcoef
    have ha_mem : a ∈ Finset.range p := Finset.mem_range.mpr (by omega)
    have hb_mem : b ∈ Finset.range (p - 1 - a + 1) := Finset.mem_range.mpr (by omega)
    have hinner : ∀ i ∈ Finset.range p,
        (∑ j ∈ Finset.range (p - 1 - i + 1),
          if Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 (p - 1 - i - j) = target
          then (((p - 1).choose i * (p - 1 - i).choose j : ℕ) : K) *
            ((pderiv 0)^[i] ((pderiv 1)^[j] ((pderiv 2)^[p - 1 - i - j] Q))).coeff m else 0) =
        if i = a then
          (((p - 1).choose a * (p - 1 - a).choose b : ℕ) : K) *
            ((pderiv 0)^[a] ((pderiv 1)^[b] ((pderiv 2)^[c] Q))).coeff m
        else 0 := by
      intro i hi
      by_cases hia : i = a
      · rw [hia, if_pos rfl, Finset.sum_eq_single b]
        · have hc_eq : p - 1 - a - b = c := by omega
          rw [hc_eq, if_pos rfl]
        · intro j _ hjb
          rw [if_neg]
          intro heq
          have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
          simp [target] at this; exact hjb this
        · intro hnot; exact absurd hb_mem hnot
      · rw [if_neg hia]
        apply Finset.sum_eq_zero
        intro j _
        rw [if_neg]
        intro heq
        have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
        simp [target] at this; exact hia this
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos ha_mem] at hcoef
    have hmult_ne : (((p - 1).choose a * (p - 1 - a).choose b : ℕ) : K) ≠ 0 := by
      intro h0
      have hdvd : p ∣ (p - 1).choose a * (p - 1 - a).choose b := (CharP.cast_eq_zero_iff K p _).mp h0
      have hfac : (p - 1).choose a * (p - 1 - a).choose b ∣ (p - 1).factorial := by
        have h1 : (p - 1).choose a * (p - 1 - a).choose b * (a.factorial * b.factorial * c.factorial) =
            (p - 1).factorial := by
          have hc1 := Nat.choose_mul_factorial_mul_factorial (show a ≤ p - 1 by omega)
          have hc2 := Nat.choose_mul_factorial_mul_factorial (show b ≤ p - 1 - a by omega)
          have hceq : p - 1 - a - b = c := by omega
          rw [hceq] at hc2
          calc (p - 1).choose a * (p - 1 - a).choose b * (a.factorial * b.factorial * c.factorial)
              = (p - 1).choose a * a.factorial * ((p - 1 - a).choose b * b.factorial * c.factorial) := by ring
            _ = (p - 1).choose a * a.factorial * (p - 1 - a).factorial := by rw [hc2]
            _ = (p - 1).factorial := hc1
        exact ⟨a.factorial * b.factorial * c.factorial, h1.symm⟩
      have hdvd_fac : p ∣ (p - 1).factorial := dvd_trans hdvd hfac
      exact prime_not_dvd_factorial (Fact.out : Nat.Prime p) (p - 1) (by omega) hdvd_fac
    exact (mul_eq_zero.mp hcoef).resolve_left hmult_ne
  intro m hm
  have hle : m 0 % p + m 1 % p + m 2 % p ≤ p - 2 := by
    by_contra hgt
    push Not at hgt
    let a := min (m 0 % p) (p - 1)
    let b := min (m 1 % p) (p - 1 - a)
    let c := p - 1 - a - b
    have habc : a + b + c = p - 1 := by omega
    have ha_le : a ≤ m 0 % p := min_le_left _ _
    have hb_le : b ≤ m 1 % p := min_le_left _ _
    have hc_le : c ≤ m 2 % p := by omega
    have hzero := hmix a b c habc
    let s : Fin 3 →₀ ℕ := m - Finsupp.single 0 a - Finsupp.single 1 b - Finsupp.single 2 c
    have hs_coeff := congrArg (fun r : Poly3 K => r.coeff s) hzero
    rw [coeff_zero] at hs_coeff
    have hiter3 : ∀ (f : Poly3 K) (d : Fin 3 →₀ ℕ),
        ((pderiv 0)^[a] ((pderiv 1)^[b] ((pderiv 2)^[c] (monomial d (f.coeff d))))).coeff s =
          if d - Finsupp.single 2 c - Finsupp.single 1 b - Finsupp.single 0 a = s
          then f.coeff d * ((d 2).descFactorial c : K) * ((d 1).descFactorial b : K) *
            ((d 0).descFactorial a : K)
          else 0 := by
      intro f d
      rw [pderiv_iter_monomial, pderiv_iter_monomial, pderiv_iter_monomial, coeff_monomial]
      have h1 : (d - Finsupp.single (2 : Fin 3) c) 1 = d 1 := by simp
      have h0 : (d - Finsupp.single (2 : Fin 3) c - Finsupp.single (1 : Fin 3) b) 0 = d 0 := by simp
      rw [h1, h0]
    have hlin3 : ∀ (f : Poly3 K),
        ((pderiv 0)^[a] ((pderiv 1)^[b] ((pderiv 2)^[c] f))).coeff s =
          ∑ d ∈ f.support,
            ((pderiv 0)^[a] ((pderiv 1)^[b] ((pderiv 2)^[c] (monomial d (f.coeff d))))).coeff s := by
      intro f
      have hlin : ∀ (i : Fin 3) (k : ℕ) (t : Finset (Fin 3 →₀ ℕ)) (g : (Fin 3 →₀ ℕ) → Poly3 K),
          (pderiv i)^[k] (∑ d ∈ t, g d) = ∑ d ∈ t, (pderiv i)^[k] (g d) := by
        intro i k t g; induction k with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply', ihk, map_sum]
          apply Finset.sum_congr rfl; intro d _; rw [Function.iterate_succ_apply']
      conv_lhs => rw [f.as_sum]
      rw [hlin, hlin, hlin, coeff_sum]
    rw [hlin3 Q] at hs_coeff
    simp only [hiter3 Q] at hs_coeff
    have hsub_eq : m - Finsupp.single 2 c - Finsupp.single 1 b - Finsupp.single 0 a = s := by
      ext j; simp only [s, Finsupp.tsub_apply]; omega
    have hdesc_ne : ∀ (x k : ℕ), k ≤ x % p → (((x.descFactorial k : ℕ) : K) ≠ 0) := by
      intro x k hk
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Nat.descFactorial_succ, Nat.cast_mul]
        refine mul_ne_zero ?_ (ihk (by omega))
        intro h0
        have hdvd := (CharP.cast_eq_zero_iff K p (x - k)).mp h0
        have hlt : x % p < p := Nat.mod_lt x (Fact.out : p.Prime).pos
        have hrem : (x - k) % p = x % p - k := by
          have hx : x = p * (x / p) + x % p := (Nat.div_add_mod x p).symm
          have hsub : x - k = p * (x / p) + (x % p - k) := by omega
          rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hzero_mod := Nat.dvd_iff_mod_eq_zero.mp hdvd
        omega
    have honly : ∀ d ∈ Q.support,
        (if d - Finsupp.single 2 c - Finsupp.single 1 b - Finsupp.single 0 a = s
         then Q.coeff d * ((d 2).descFactorial c : K) * ((d 1).descFactorial b : K) * ((d 0).descFactorial a : K)
         else 0) =
        if d = m then
          Q.coeff m * ((m 2).descFactorial c : K) * ((m 1).descFactorial b : K) * ((m 0).descFactorial a : K)
        else 0 := by
      intro d _
      by_cases hdm : d = m
      · subst hdm; rw [if_pos hsub_eq, if_pos rfl]
      · rw [if_neg hdm]
        split_ifs with heq
        · by_cases hge : a ≤ d 0 ∧ b ≤ d 1 ∧ c ≤ d 2
          · exfalso; apply hdm; ext j
            have hm0 : a ≤ m 0 := ha_le.trans (Nat.mod_le _ _)
            have hm1 : b ≤ m 1 := hb_le.trans (Nat.mod_le _ _)
            have hm2 : c ≤ m 2 := hc_le.trans (Nat.mod_le _ _)
            fin_cases j
            · change d 0 = m 0; have hj := congrArg (fun f : Fin 3 →₀ ℕ => f 0) (heq.trans hsub_eq.symm); simp at hj; omega
            · change d 1 = m 1; have hj := congrArg (fun f : Fin 3 →₀ ℕ => f 1) (heq.trans hsub_eq.symm); simp at hj; omega
            · change d 2 = m 2; have hj := congrArg (fun f : Fin 3 →₀ ℕ => f 2) (heq.trans hsub_eq.symm); simp at hj; omega
          · push Not at hge
            by_cases h0 : d 0 < a
            · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h0]
            · by_cases h1 : d 1 < b
              · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h1]
              · have h2 : d 2 < c := hge (by omega) (by omega)
                simp [Nat.descFactorial_eq_zero_iff_lt.mpr h2]
        · rfl
    rw [Finset.sum_congr rfl honly, Finset.sum_ite_eq', if_pos hm] at hs_coeff
    have hprod_ne : Q.coeff m * ((m 2).descFactorial c : K) * ((m 1).descFactorial b : K) *
        ((m 0).descFactorial a : K) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (MvPolynomial.mem_support_iff.mp hm)
        (hdesc_ne (m 2) c hc_le)) (hdesc_ne (m 1) b hb_le)) (hdesc_ne (m 0) a ha_le)
    exact hprod_ne hs_coeff
  have hm_deg : m 0 + m 1 + m 2 = (p - 2) * (Fintype.card K + 1) + D := by
    have h1 : m.degree = (p - 2) * (Fintype.card K + 1) + D := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp hm) (hQhom.coeff_eq_zero hne)
    rw [← finsupp_degree_fin3]; exact h1
  have hpq : p ∣ Fintype.card K := card_dvd_char (K := K) (p := p)
  have hmod1 : (m 0 + m 1 + m 2) % p = p - 2 := by
    rw [hm_deg]
    rcases hpq with ⟨k1, hk1⟩
    rcases hD with ⟨k2, hk2⟩
    have hrew : (p - 2) * (p * k1 + 1) + p * k2 = p * ((p - 2) * k1 + k2) + (p - 2) := by ring
    rw [hk1, hk2, hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hmod2 : (m 0 % p + m 1 % p + m 2 % p) % p = (m 0 + m 1 + m 2) % p := by
    calc (m 0 % p + m 1 % p + m 2 % p) % p
        = ((m 0 % p + m 1 % p) % p + m 2 % p % p) % p := by rw [Nat.add_mod]
      _ = ((m 0 + m 1) % p + m 2 % p) % p := by rw [Nat.mod_mod, ← Nat.add_mod (m 0) (m 1)]
      _ = (m 0 + m 1 + m 2) % p := by rw [← Nat.add_mod]
  rw [Nat.mod_eq_of_lt (by omega)] at hmod2
  omega

/-! ### Curl Identity (`Y · ∇Q = 0`) & Invariant Representation (`Q = L_X(M)`) -/

omit [Fact p.Prime] in
lemma Y_dot_grad_Q_eq_zero {P Q : Poly3 K} {D : ℕ}
    (hp3 : 3 ≤ p) (hD : p ∣ D)
    (hsyz : ∀ j : Fin 3, pderiv j P = Q * Mvec K j)
    (hQhom : Q.IsHomogeneous ((p - 2) * (Fintype.card K + 1) + D)) :
    X 0 ^ Fintype.card K * pderiv 0 Q +
    X 1 ^ Fintype.card K * pderiv 1 Q +
    X 2 ^ Fintype.card K * pderiv 2 Q = 0 := by
  have hcurl : pderiv 1 (pderiv 2 P) - pderiv 2 (pderiv 1 P) = 0 := by
    rw [pderiv_comm 1 2 P, sub_self]
  rw [hsyz 2, hsyz 1, pderiv_mul, pderiv_mul] at hcurl
  have ⟨_, _, _, _, _, h21, _, h12, _⟩ := pderiv_Mvec (K := K)
  rw [h12, h21] at hcurl
  have heul := euler_homog (K := K) hQhom
  have hdeg_cast : (((p - 2) * (Fintype.card K + 1) + D : ℕ) : K) = -2 := by
    have hq0 : (Fintype.card K : K) = 0 := card_cast_zero (K := K)
    have hD0 : (D : K) = 0 := (CharP.cast_eq_zero_iff K p D).mpr hD
    have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
    have hpm2 : ((p - 2 : ℕ) : K) = -2 := by
      have h1 : ((p - 2 + 2 : ℕ) : K) = (p : K) := by rw [Nat.sub_add_cancel (by omega)]
      push_cast at h1; linear_combination h1 + hp0
    push_cast; rw [hq0, hD0, hpm2]; ring
  rw [hdeg_cast, map_neg, map_ofNat] at heul
  have hX0 : X 0 * (X 0 ^ Fintype.card K * pderiv 0 Q +
      X 1 ^ Fintype.card K * pderiv 1 Q + X 2 ^ Fintype.card K * pderiv 2 Q) = 0 := by
    simp only [Mvec] at hcurl
    linear_combination hcurl + X 0 ^ Fintype.card K * heul
  exact (mul_eq_zero.mp hX0).resolve_left (MvPolynomial.X_ne_zero 0)

def evTGen (i : Fin 6) : Polynomial (S6 K) :=
  match i with
  | ⟨0, _⟩ => Polynomial.C (X 0)
  | ⟨1, _⟩ => Polynomial.C (X 1)
  | ⟨2, _⟩ => Polynomial.C (X 2)
  | ⟨3, _⟩ => Polynomial.C (X 0 * X 3) + Polynomial.X * Polynomial.C (X 0)
  | ⟨4, _⟩ => Polynomial.C (X 0 * X 4) + Polynomial.X * Polynomial.C (X 1)
  | ⟨5, _⟩ => Polynomial.C (X 0 * X 5) + Polynomial.X * Polynomial.C (X 2)

/-- Evaluation `evT : S6 K →+* Polynomial (S6 K)` sending `Y_i ↦ C(Y_i)`, `x_i ↦ C(Y_0 x_i) + T C(Y_i)`. -/
def evT : S6 K →+* Polynomial (S6 K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) evTGen

/-- Formal directional derivative `D_Y F = Y_0 ∂_{x_0} F + Y_1 ∂_{x_1} F + Y_2 ∂_{x_2} F` on `S6 K`. -/
def derivY (F : S6 K) : S6 K :=
  X 0 * pderiv 3 F + X 1 * pderiv 4 F + X 2 * pderiv 5 F

omit [Fintype K] p [Fact p.Prime] [CharP K p] in
lemma derivative_evT (F : S6 K) :
    Polynomial.derivative (evT F) = evT (derivY F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    have hdy : derivY (C a : S6 K) = 0 := by simp [derivY]
    rw [hdy, map_zero, evT, eval₂Hom_C, RingHom.comp_apply, Polynomial.derivative_C]
  | add f g hf hg =>
    have hdy : derivY (f + g) = derivY f + derivY g := by simp [derivY]; ring
    rw [map_add, map_add, hf, hg, hdy, map_add]
  | mul_X f i hf =>
    have hdy : derivY (f * X i) = derivY f * X i + f * derivY (X i) := by
      simp only [derivY, pderiv_mul]; ring
    have hgen : Polynomial.derivative (evT (X i : S6 K)) = evT (derivY (X i : S6 K)) := by
      have hevX : ∀ j : Fin 6, evT (K := K) (X j : S6 K) = evTGen j := fun j => by simp [evT]
      rw [hevX]
      fin_cases i
      · change Polynomial.derivative (evTGen 0) = evT (derivY (X (0 : Fin 6) : S6 K))
        have h0 : derivY (X (0 : Fin 6) : S6 K) = 0 := by simp [derivY, pderiv_X]
        rw [h0, map_zero]; exact Polynomial.derivative_C
      · change Polynomial.derivative (evTGen 1) = evT (derivY (X (1 : Fin 6) : S6 K))
        have h0 : derivY (X (1 : Fin 6) : S6 K) = 0 := by simp [derivY, pderiv_X]
        rw [h0, map_zero]; exact Polynomial.derivative_C
      · change Polynomial.derivative (evTGen 2) = evT (derivY (X (2 : Fin 6) : S6 K))
        have h0 : derivY (X (2 : Fin 6) : S6 K) = 0 := by simp [derivY, pderiv_X]
        rw [h0, map_zero]; exact Polynomial.derivative_C
      · change Polynomial.derivative (evTGen 3) = evT (derivY (X (3 : Fin 6) : S6 K))
        have h0 : derivY (X (3 : Fin 6) : S6 K) = X 0 := by simp [derivY, pderiv_X]
        rw [h0, hevX]
        change Polynomial.derivative (Polynomial.C (X 0 * X 3) + Polynomial.X * Polynomial.C (X 0)) = Polynomial.C (X 0)
        rw [map_add, Polynomial.derivative_C, zero_add, Polynomial.derivative_mul,
          Polynomial.derivative_X, Polynomial.derivative_C, mul_zero, add_zero, one_mul]
      · change Polynomial.derivative (evTGen 4) = evT (derivY (X (4 : Fin 6) : S6 K))
        have h0 : derivY (X (4 : Fin 6) : S6 K) = X 1 := by simp [derivY, pderiv_X]
        rw [h0, hevX]
        change Polynomial.derivative (Polynomial.C (X 0 * X 4) + Polynomial.X * Polynomial.C (X 1)) = Polynomial.C (X 1)
        rw [map_add, Polynomial.derivative_C, zero_add, Polynomial.derivative_mul,
          Polynomial.derivative_X, Polynomial.derivative_C, mul_zero, add_zero, one_mul]
      · change Polynomial.derivative (evTGen 5) = evT (derivY (X (5 : Fin 6) : S6 K))
        have h0 : derivY (X (5 : Fin 6) : S6 K) = X 2 := by simp [derivY, pderiv_X]
        rw [h0, hevX]
        change Polynomial.derivative (Polynomial.C (X 0 * X 5) + Polynomial.X * Polynomial.C (X 2)) = Polynomial.C (X 2)
        rw [map_add, Polynomial.derivative_C, zero_add, Polynomial.derivative_mul,
          Polynomial.derivative_X, Polynomial.derivative_C, mul_zero, add_zero, one_mul]
    rw [map_mul, Polynomial.derivative_mul, hf, hdy, map_add, map_mul, map_mul, hgen]

omit [Fintype K] p [Fact p.Prime] [CharP K p] in
lemma natDegree_evT_le {F : S6 K} {n : ℕ}
    (hF : ∀ m ∈ F.support, m 3 + m 4 + m 5 ≤ n) :
    (evT F).natDegree ≤ n := by
  have hgen_deg : ∀ k : Fin 6, (evTGen (K := K) k).natDegree ≤ if k.val < 3 then 0 else 1 := by
    have hlin : ∀ a b : S6 K, (Polynomial.C a + Polynomial.X * Polynomial.C b).natDegree ≤ 1 := fun a b => by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [Polynomial.natDegree_C]; exact Nat.zero_le 1
      · refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, add_zero]
        exact Polynomial.natDegree_X_le
    intro k
    fin_cases k
    · exact le_of_eq (Polynomial.natDegree_C _)
    · exact le_of_eq (Polynomial.natDegree_C _)
    · exact le_of_eq (Polynomial.natDegree_C _)
    · exact hlin _ _
    · exact hlin _ _
    · exact hlin _ _
  have h1 : ∀ (k : Fin 6) (e : ℕ), (evTGen (K := K) k ^ e).natDegree ≤ if k.val < 3 then 0 else e := by
    intro k e
    refine (Polynomial.natDegree_pow_le).trans ?_
    have hk := hgen_deg k
    split_ifs at hk ⊢
    · exact (Nat.mul_le_mul_left e hk).trans (by rw [mul_zero])
    · exact (Nat.mul_le_mul_left e hk).trans (by rw [mul_one])
  rw [F.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [evT, MvPolynomial.eval₂Hom_monomial]
  apply (Polynomial.natDegree_mul_le).trans
  rw [RingHom.comp_apply, Polynomial.natDegree_C, zero_add]
  apply (Polynomial.natDegree_prod_le _ _).trans
  have hsum_le : (∑ k ∈ m.support, (evTGen (K := K) k ^ m k).natDegree) ≤
      ∑ k : Fin 6, (if k.val < 3 then 0 else m k) := by
    calc _ ≤ ∑ k ∈ m.support, (if k.val < 3 then 0 else m k) :=
          Finset.sum_le_sum (fun k _ => h1 k (m k))
      _ ≤ ∑ k : Fin 6, (if k.val < 3 then 0 else m k) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  apply hsum_le.trans
  have h345 : (∑ k : Fin 6, (if k.val < 3 then 0 else m k)) = m 3 + m 4 + m 5 := by
    simp [Fin.sum_univ_six]
  rw [h345]; exact hF m hm

/-- Lift `F(Y, x) ↦ F(Y, 0, -Z₂, Z₁)` into `R6 K` so `phiCross (liftToR6 F) = eval (-X 3) (evT F)`. -/
def liftToR6 : S6 K →+* R6 K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin 6 =>
    match i with
    | ⟨0, _⟩ => Y0
    | ⟨1, _⟩ => Y1
    | ⟨2, _⟩ => Y2
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => -Z2
    | ⟨5, _⟩ => Z1

omit [Fintype K] p [Fact p.Prime] [CharP K p] in
lemma eval_negX3_evT (G : S6 K) : Polynomial.eval (-X 3 : S6 K) (evT G) = phiCross (liftToR6 G) := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [evT, liftToR6, eval₂Hom_C, eval₂Hom_C, RingHom.comp_apply, Polynomial.eval_C, phiCross, eval₂Hom_C]
  | add f g hf hg =>
    rw [map_add, map_add, map_add, Polynomial.eval_add, hf, hg]
  | mul_X f i hf =>
    have hX : Polynomial.eval (-X 3 : S6 K) (evT (X i)) = phiCross (liftToR6 (X i)) := by
      fin_cases i
      · simp [evT, evTGen, liftToR6, phiCross, Y0]
      · simp [evT, evTGen, liftToR6, phiCross, Y1]
      · simp [evT, evTGen, liftToR6, phiCross, Y2]
      · simp [evT, evTGen, liftToR6, phiCross]
      · simp [evT, evTGen, liftToR6, phiCross, Z2]; ring
      · simp [evT, evTGen, liftToR6, phiCross, Z1]; ring
    rw [map_mul, map_mul, map_mul, Polynomial.eval_mul, hf, hX]

omit [Fintype K] [Fact p.Prime] in
/-- **Translation-Invariance ⇒ Image of `phiCross` (Layer 6 Bridge):**
If `F ∈ S6 K` is homogeneous of `x`-degree `n < p` and `Y · ∇_x F = 0`, then `F = phiCross B`! -/
theorem mem_range_phiCross_of_derivY_eq_zero {F : S6 K} {n : ℕ} (hn : n < p)
    (hFx : ∀ m ∈ F.support, m 3 + m 4 + m 5 = n) (hDY : derivY F = 0) :
    ∃ B : R6 K, F = phiCross B := by
  have hderiv0 : Polynomial.derivative (evT F) = 0 := by rw [derivative_evT, hDY, map_zero]
  have hdeg : (evT F).natDegree < p :=
    lt_of_le_of_lt (natDegree_evT_le (fun m hm => le_of_eq (hFx m hm))) hn
  have hconst : evT F = Polynomial.C ((evT F).coeff 0) := by
    apply Polynomial.ext
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [Polynomial.coeff_C_of_ne_zero hk0]
      by_cases hkl : k ≤ (evT F).natDegree
      · have hkp : k < p := lt_of_le_of_lt hkl hdeg
        have hc := congrArg (fun r : Polynomial (S6 K) => r.coeff (k - 1)) hderiv0
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, show k - 1 + 1 = k by omega] at hc
        have hk_ne : (k : K) ≠ 0 := by
          intro h0
          have hdvd := (CharP.cast_eq_zero_iff K p k).mp h0
          exact hk0 (Nat.eq_zero_of_dvd_of_lt hdvd hkp)
        have hcast : ((k - 1 : ℕ) : S6 K) + 1 = C (k : K) := by
          rw [show (1 : S6 K) = ((1 : ℕ) : S6 K) from Nat.cast_one.symm, ← Nat.cast_add,
            show k - 1 + 1 = k by omega, map_natCast]
        rw [hcast, mul_comm] at hc
        exact (mul_eq_zero.mp hc).resolve_left (fun h => hk_ne (MvPolynomial.C_eq_zero.mp h))
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have heval_eq : Polynomial.eval (0 : S6 K) (evT F) = Polynomial.eval (-X 3) (evT F) := by
    conv_lhs => rw [hconst]
    conv_rhs => rw [hconst]
    simp
  have hev0 : Polynomial.eval (0 : S6 K) (evT F) = (X 0 : S6 K) ^ n * F := by
    rw [F.as_sum, map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hm345 := hFx m hm
    have hev_m : Polynomial.eval (0 : S6 K) (evT (monomial m (F.coeff m))) =
        MvPolynomial.C (F.coeff m) * m.prod (fun i e => (if i.val < 3 then X i else X 0 * X i : S6 K) ^ e) := by
      rw [evT, MvPolynomial.eval₂Hom_monomial, Polynomial.eval_mul, RingHom.comp_apply, Polynomial.eval_C,
        Finsupp.prod, Polynomial.eval_prod]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [Polynomial.eval_pow]
      fin_cases i <;> simp [evTGen]
    rw [hev_m]
    have hprod : m.prod (fun i e => (if i.val < 3 then X i else X 0 * X i : S6 K) ^ e) =
        X 0 ^ (m 3 + m 4 + m 5) * m.prod (fun i e => (X i : S6 K) ^ e) := by
      have hfac : ∀ i : Fin 6, ∀ e : ℕ,
          (if i.val < 3 then X i else X 0 * X i : S6 K) ^ e =
            X 0 ^ (if i.val < 3 then 0 else e) * X i ^ e := by
        intro i e; fin_cases i <;> simp [mul_pow]
      rw [Finsupp.prod, Finset.prod_congr rfl (fun i _ => hfac i (m i)), Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      congr 1; congr 1
      have hsum_all : (∑ i ∈ m.support, if i.val < 3 then 0 else m i) =
          ∑ i : Fin 6, if i.val < 3 then 0 else m i := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hnot
        have h0 : m i = 0 := Finsupp.notMem_support_iff.mp hnot
        simp [h0]
      rw [hsum_all]; simp [Fin.sum_univ_six]
    rw [hprod, hm345, monomial_eq]; ring
  rw [hev0, eval_negX3_evT] at heval_eq
  exact phiCross_denominator_removal n F (liftToR6 F) heval_eq

/-- Evaluation `evalXZ : R6 K →+* Poly3 K` sending `X 0..2 ↦ X 0..2`, `X 3..5 ↦ Mvec 0..2`. -/
def evalXZ : R6 K →+* Poly3 K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin 6 =>
    match i with
    | ⟨0, _⟩ => X 0
    | ⟨1, _⟩ => X 1
    | ⟨2, _⟩ => X 2
    | ⟨3, _⟩ => Mvec K 0
    | ⟨4, _⟩ => Mvec K 1
    | ⟨5, _⟩ => Mvec K 2

/-- Evaluation `evYX : S6 K →+* Poly3 K` sending `Y_j ↦ X_j^q`, `x_j ↦ X_j`. -/
def evYX : S6 K →+* Poly3 K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin 6 =>
    match i with
    | ⟨0, _⟩ => X 0 ^ Fintype.card K
    | ⟨1, _⟩ => X 1 ^ Fintype.card K
    | ⟨2, _⟩ => X 2 ^ Fintype.card K
    | ⟨3, _⟩ => X 0
    | ⟨4, _⟩ => X 1
    | ⟨5, _⟩ => X 2

/-- Substitution `liftYtoXq : R6 K →+* R6 K` sending `Y_j ↦ X_j^q`, `Z_j ↦ Z_j`. -/
def liftYtoXq : R6 K →+* R6 K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin 6 =>
    match i with
    | ⟨0, _⟩ => X 0 ^ Fintype.card K
    | ⟨1, _⟩ => X 1 ^ Fintype.card K
    | ⟨2, _⟩ => X 2 ^ Fintype.card K
    | ⟨3, _⟩ => X 3
    | ⟨4, _⟩ => X 4
    | ⟨5, _⟩ => X 5

omit [Fintype K] p [Fact p.Prime] [CharP K p] in
lemma monomial_fin6_eq (s : Fin 6 →₀ ℕ) (a : K) :
    (monomial s a : R6 K) =
      C a * (X 0 ^ s 0 * X 1 ^ s 1 * X 2 ^ s 2 * X 3 ^ s 3 * X 4 ^ s 4 * X 5 ^ s 5) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_six]

omit p [Fact p.Prime] [CharP K p] in
lemma evYX_monomial (s : Fin 6 →₀ ℕ) (a : K) :
    evYX (monomial s a) =
      monomial (Finsupp.single 0 (s 3 + Fintype.card K * s 0) +
        Finsupp.single 1 (s 4 + Fintype.card K * s 1) +
        Finsupp.single 2 (s 5 + Fintype.card K * s 2)) a := by
  conv_lhs => rw [monomial_fin6_eq]
  simp only [map_mul, map_pow, evYX, eval₂Hom_C, eval₂Hom_X']
  simp only [← pow_mul]
  simp only [X_pow_eq_monomial, monomial_mul, C_mul_monomial, mul_one]
  apply congrArg (fun e => monomial e a)
  ext j; fin_cases j <;> simp <;> ring

omit p [Fact p.Prime] [CharP K p] in
lemma liftYtoXq_monomial (s : Fin 6 →₀ ℕ) (a : K) :
    liftYtoXq (monomial s a) =
      monomial (Finsupp.single 0 (Fintype.card K * s 0) +
        Finsupp.single 1 (Fintype.card K * s 1) +
        Finsupp.single 2 (Fintype.card K * s 2) +
        Finsupp.single 3 (s 3) + Finsupp.single 4 (s 4) + Finsupp.single 5 (s 5)) a := by
  conv_lhs => rw [monomial_fin6_eq]
  simp only [map_mul, map_pow, liftYtoXq, eval₂Hom_C, eval₂Hom_X']
  simp only [← pow_mul]
  simp only [X_pow_eq_monomial, monomial_mul, C_mul_monomial, mul_one]

omit p [Fact p.Prime] [CharP K p] in
lemma pderiv_evYX (G : S6 K) :
    pderiv 0 (evYX G) = evYX (pderiv 3 G) ∧
    pderiv 1 (evYX G) = evYX (pderiv 4 G) ∧
    pderiv 2 (evYX G) = evYX (pderiv 5 G) := by
  have h1 : ∀ (j : Fin 3) (j3 : Fin 6), j3.val = j.val + 3 →
      pderiv j (evYX G) = evYX (pderiv j3 G) := by
    intro j j3 hj3
    induction G using MvPolynomial.induction_on with
    | C a => simp [evYX]
    | add g₁ g₂ hg₁ hg₂ => simp [hg₁, hg₂]
    | mul_X g k hg =>
      have hX : pderiv j (evYX (X k : S6 K)) = evYX (pderiv j3 (X k : S6 K)) := by
        have hq0 := pderiv_X_pow_card (K := K)
        fin_cases j <;> fin_cases j3 <;> simp at hj3 <;>
          fin_cases k <;> simp [evYX, pderiv_X, hq0]
      rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hg, hX]
  exact ⟨h1 0 3 rfl, h1 1 4 rfl, h1 2 5 rfl⟩

omit p [Fact p.Prime] [CharP K p] in
lemma evalXZ_liftYtoXq (B : R6 K) : evalXZ (liftYtoXq B) = evYX (phiCross B) := by
  induction B using MvPolynomial.induction_on with
  | C a => simp [evalXZ, liftYtoXq, evYX, phiCross]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    have hX : evalXZ (liftYtoXq (X i : R6 K)) = evYX (phiCross (X i : R6 K)) := by
      fin_cases i
      · simp [evalXZ, liftYtoXq, evYX, phiCross]
      · simp [evalXZ, liftYtoXq, evYX, phiCross]
      · simp [evalXZ, liftYtoXq, evYX, phiCross]
      · simp [evalXZ, liftYtoXq, evYX, phiCross, Mvec]
      · simp [evalXZ, liftYtoXq, evYX, phiCross, Mvec]
      · simp [evalXZ, liftYtoXq, evYX, phiCross, Mvec]
    rw [map_mul, map_mul, map_mul, map_mul, hf, hX]

omit [Fintype K] p [Fact p.Prime] [CharP K p] in
lemma phiCross_bideg (s : Fin 6 →₀ ℕ) (a : K) (m : Fin 6 →₀ ℕ)
    (hm : (phiCross (monomial s a)).coeff m ≠ 0) :
    m 3 + m 4 + m 5 = s 3 + s 4 + s 5 ∧
    m 0 + m 1 + m 2 = (s 0 + s 1 + s 2) + (s 3 + s 4 + s 5) := by
  have hsub : ∀ (P : R6 K) (dy dx : ℕ),
      (∀ u ∈ P.support, u 0 + u 1 + u 2 = dy ∧ u 3 + u 4 + u 5 = dx) →
      ∀ (Q : R6 K) (dy' dx' : ℕ),
      (∀ u ∈ Q.support, u 0 + u 1 + u 2 = dy' ∧ u 3 + u 4 + u 5 = dx') →
      ∀ u ∈ (P * Q).support, u 0 + u 1 + u 2 = dy + dy' ∧ u 3 + u 4 + u 5 = dx + dx' := by
    intro P dy dx hP Q dy' dx' hQ u hu
    have hne := MvPolynomial.mem_support_iff.mp hu
    rw [MvPolynomial.coeff_mul] at hne
    obtain ⟨⟨v, w⟩, hvw, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hv : v ∈ P.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne')
    have hw : w ∈ Q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne')
    rw [← Finset.mem_antidiagonal.mp hvw]
    have ⟨hv1, hv2⟩ := hP v hv
    have ⟨hw1, hw2⟩ := hQ w hw
    exact ⟨by simp only [Finsupp.add_apply]; omega, by simp only [Finsupp.add_apply]; omega⟩
  have hpow : ∀ (P : R6 K) (dy dx e : ℕ),
      (∀ u ∈ P.support, u 0 + u 1 + u 2 = dy ∧ u 3 + u 4 + u 5 = dx) →
      ∀ u ∈ (P ^ e).support, u 0 + u 1 + u 2 = e * dy ∧ u 3 + u 4 + u 5 = e * dx := by
    intro P dy dx e hP
    induction e with
    | zero =>
      intro u hu
      have hne := MvPolynomial.mem_support_iff.mp hu
      rw [pow_zero, show (1 : R6 K) = monomial 0 1 from rfl, coeff_monomial] at hne
      split_ifs at hne with h0
      · subst h0; simp
      · exact absurd rfl hne
    | succ e ih =>
      intro u hu
      rw [pow_succ] at hu
      have ⟨h1, h2⟩ := hsub (P ^ e) (e * dy) (e * dx) ih P dy dx hP u hu
      exact ⟨by nlinarith, by nlinarith⟩
  have hgen : ∀ (i : Fin 6) (u : Fin 6 →₀ ℕ),
      u ∈ (phiCross (K := K) (X i)).support →
      u 0 + u 1 + u 2 = 1 ∧ u 3 + u 4 + u 5 = (if i.val < 3 then 0 else 1) := by
    intro i u hu
    have hne := MvPolynomial.mem_support_iff.mp hu
    have hmon2 : ∀ (j k : Fin 6), (X j * X k : S6 K) =
        monomial (Finsupp.single j 1 + Finsupp.single k 1) 1 := fun j k => by
      rw [show (X j : S6 K) = monomial (Finsupp.single j 1) 1 from rfl,
        show (X k : S6 K) = monomial (Finsupp.single k 1) 1 from rfl, monomial_mul, mul_one]
    have hdiff : ∀ (a b : Fin 6 →₀ ℕ),
        ((if a = u then (1 : K) else 0) - (if b = u then (1 : K) else 0)) ≠ 0 →
        u = a ∨ u = b := by
      intro a b h
      by_cases h1 : a = u
      · exact Or.inl h1.symm
      · by_cases h2 : b = u
        · exact Or.inr h2.symm
        · rw [if_neg h1, if_neg h2, sub_self] at h; exact absurd rfl h
    fin_cases i
    · simp only [phiCross, eval₂Hom_X', show (X (0 : Fin 6) : S6 K) = monomial (Finsupp.single 0 1) 1 from rfl,
        coeff_monomial] at hne
      by_cases h0 : Finsupp.single (0 : Fin 6) 1 = u
      · subst h0; simp
      · rw [if_neg h0] at hne; exact absurd rfl hne
    · simp only [phiCross, eval₂Hom_X', show (X (1 : Fin 6) : S6 K) = monomial (Finsupp.single 1 1) 1 from rfl,
        coeff_monomial] at hne
      by_cases h0 : Finsupp.single (1 : Fin 6) 1 = u
      · subst h0; simp
      · rw [if_neg h0] at hne; exact absurd rfl hne
    · simp only [phiCross, eval₂Hom_X', show (X (2 : Fin 6) : S6 K) = monomial (Finsupp.single 2 1) 1 from rfl,
        coeff_monomial] at hne
      by_cases h0 : Finsupp.single (2 : Fin 6) 1 = u
      · subst h0; simp
      · rw [if_neg h0] at hne; exact absurd rfl hne
    · simp only [phiCross, eval₂Hom_X', hmon2, coeff_sub, coeff_monomial] at hne
      rcases hdiff _ _ hne with rfl | rfl <;> simp
    · simp only [phiCross, eval₂Hom_X', hmon2, coeff_sub, coeff_monomial] at hne
      rcases hdiff _ _ hne with rfl | rfl <;> simp
    · simp only [phiCross, eval₂Hom_X', hmon2, coeff_sub, coeff_monomial] at hne
      rcases hdiff _ _ hne with rfl | rfl <;> simp
  have hmon_eq : phiCross (monomial s a) =
      C a * ((phiCross (X 0)) ^ s 0 * (phiCross (X 1)) ^ s 1 * (phiCross (X 2)) ^ s 2 *
        (phiCross (X 3)) ^ s 3 * (phiCross (X 4)) ^ s 4 * (phiCross (X 5)) ^ s 5) := by
    rw [monomial_fin6_eq]
    simp only [map_mul, map_pow, phiCross, eval₂Hom_C]
  rw [hmon_eq, coeff_C_mul] at hm
  have hm' : m ∈ ((phiCross (K := K) (X 0)) ^ s 0 * (phiCross (X 1)) ^ s 1 * (phiCross (X 2)) ^ s 2 *
      (phiCross (X 3)) ^ s 3 * (phiCross (X 4)) ^ s 4 * (phiCross (X 5)) ^ s 5).support :=
    MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)
  have h0 := hpow _ 1 0 (s 0) (fun u hu => by simpa using hgen 0 u hu)
  have h1 := hpow _ 1 0 (s 1) (fun u hu => by simpa using hgen 1 u hu)
  have h2 := hpow _ 1 0 (s 2) (fun u hu => by simpa using hgen 2 u hu)
  have h3 := hpow _ 1 1 (s 3) (fun u hu => by simpa using hgen 3 u hu)
  have h4 := hpow _ 1 1 (s 4) (fun u hu => by simpa using hgen 4 u hu)
  have h5 := hpow _ 1 1 (s 5) (fun u hu => by simpa using hgen 5 u hu)
  have h01 := hsub _ _ _ h0 _ _ _ h1
  have h012 := hsub _ _ _ h01 _ _ _ h2
  have h0123 := hsub _ _ _ h012 _ _ _ h3
  have h01234 := hsub _ _ _ h0123 _ _ _ h4
  have ⟨hy, hx⟩ := hsub _ _ _ h01234 _ _ _ h5 m hm'
  exact ⟨by omega, by omega⟩

/-- **Main Layer 6 Theorem (`exists_invariant_L`):**
Given `∇P = Q • Mvec` with `Q` homogeneous of degree `(p - 2)(q + 1) + D`, `p ∣ D`, `q ≥ p²`,
there exists `L : R6 K` (`K[X₀, X₁, X₂, Z₀, Z₁, Z₂]`) homogeneous of degree `p - 2` in `Z`,
with homogeneous `p`-th-power `X`-coefficients of degree `D`, such that `evalXZ L = Q`! -/
theorem exists_invariant_L {P Q : Poly3 K} {D : ℕ}
    (hp3 : 3 ≤ p) (hq : p * p ≤ Fintype.card K) (hD : p ∣ D)
    (hsyz : ∀ j : Fin 3, pderiv j P = Q * Mvec K j)
    (hQhom : Q.IsHomogeneous ((p - 2) * (Fintype.card K + 1) + D)) :
    ∃ L : R6 K,
      (∀ m ∈ L.support, m 3 + m 4 + m 5 = p - 2 ∧
        p ∣ m 0 ∧ p ∣ m 1 ∧ p ∣ m 2 ∧
        m 0 + m 1 + m 2 = D) ∧
      evalXZ L = Q := by
  let q := Fintype.card K
  have hqp : p ∣ q := card_dvd_char (K := K) (p := p)
  let r := q / p
  have hpr : p * r = q := Nat.mul_div_cancel' hqp
  have hr_pos : 0 < r := by
    have : p ≤ r := by nlinarith
    omega
  have hres := residue_sum_eq_p_sub_two hp3 hD hsyz hQhom
  have hYgrad := Y_dot_grad_Q_eq_zero hp3 hD hsyz hQhom
  let bKey (d : Fin 3 →₀ ℕ) : Fin 3 → ℕ := fun j => (d j / p) % r
  let bSet : Finset (Fin 3 → ℕ) := Q.support.image bKey
  let slicePoly (b : Fin 3 → ℕ) : S6 K :=
    ∑ d ∈ Q.support.filter (fun d => bKey d = b),
      monomial (Finsupp.single 0 (d 0 / q) + Finsupp.single 1 (d 1 / q) + Finsupp.single 2 (d 2 / q) +
        Finsupp.single 3 (d 0 % p) + Finsupp.single 4 (d 1 % p) + Finsupp.single 5 (d 2 % p))
        (Q.coeff d)
  have hd_recon : ∀ (d : Fin 3 →₀ ℕ) (j : Fin 3),
      d j = d j % p + p * bKey d j + q * (d j / q) := by
    intro d j
    have h1 : d j = p * (d j / p) + d j % p := (Nat.div_add_mod (d j) p).symm
    have h2 : d j / p = r * ((d j / p) / r) + (d j / p) % r := (Nat.div_add_mod (d j / p) r).symm
    have h3 : (d j / p) / r = d j / q := by rw [Nat.div_div_eq_div_mul, hpr]
    rw [h3] at h2
    dsimp only [bKey]
    calc d j = p * (r * (d j / q) + (d j / p) % r) + d j % p := by rw [← h2]; exact h1
      _ = d j % p + p * ((d j / p) % r) + (p * r) * (d j / q) := by ring
      _ = d j % p + p * ((d j / p) % r) + q * (d j / q) := by rw [hpr]
  let Wpow (b : Fin 3 → ℕ) : Poly3 K :=
    monomial (Finsupp.single 0 (p * b 0) + Finsupp.single 1 (p * b 1) + Finsupp.single 2 (p * b 2)) 1
  have hQ_decomp : Q = ∑ b ∈ bSet, Wpow b * evYX (slicePoly b) := by
    conv_lhs => rw [Q.as_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := bKey) (t := bSet)
      (fun d hd => Finset.mem_image_of_mem _ hd) (fun d => monomial d (Q.coeff d))]
    apply Finset.sum_congr rfl
    intro b _
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hbd : bKey d = b := (Finset.mem_filter.mp hd).2
    rw [evYX_monomial]
    dsimp only [Wpow]
    rw [monomial_mul, one_mul]
    apply congrArg (fun e => monomial e (Q.coeff d))
    ext j
    fin_cases j
    · have hr0 := hd_recon d 0; rw [hbd] at hr0; change d 0 = _; simp [q] at hr0 ⊢; omega
    · have hr1 := hd_recon d 1; rw [hbd] at hr1; change d 1 = _; simp [q] at hr1 ⊢; omega
    · have hr2 := hd_recon d 2; rw [hbd] at hr2; change d 2 = _; simp [q] at hr2 ⊢; omega
  have hderivY_zero : ∀ b ∈ bSet, derivY (slicePoly b) = 0 := by
    intro b hb
    have hsum_zero : ∑ b' ∈ bSet, Wpow b' * evYX (derivY (slicePoly b')) = 0 := by
      have hterm : ∀ b' ∈ bSet,
          Wpow b' * evYX (derivY (slicePoly b')) =
            X 0 ^ q * pderiv 0 (Wpow b' * evYX (slicePoly b')) +
            X 1 ^ q * pderiv 1 (Wpow b' * evYX (slicePoly b')) +
            X 2 ^ q * pderiv 2 (Wpow b' * evYX (slicePoly b')) := by
        intro b' _
        have hW_pderiv : ∀ j : Fin 3, pderiv j (Wpow b') = 0 := by
          intro j
          dsimp only [Wpow]
          rw [pderiv_monomial]
          have hdvd : p ∣ ((Finsupp.single (0 : Fin 3) (p * b' 0) + Finsupp.single 1 (p * b' 1) +
              Finsupp.single 2 (p * b' 2) : Fin 3 →₀ ℕ) j) := by
            fin_cases j <;> simp
          have h0 : ((((Finsupp.single (0 : Fin 3) (p * b' 0) + Finsupp.single 1 (p * b' 1) +
              Finsupp.single 2 (p * b' 2) : Fin 3 →₀ ℕ) j) : ℕ) : K) = 0 :=
            (CharP.cast_eq_zero_iff K p _).mpr hdvd
          rw [h0, mul_zero, map_zero]
        have ⟨hp0, hp1, hp2⟩ := pderiv_evYX (K := K) (slicePoly b')
        simp only [pderiv_mul, hW_pderiv, zero_mul, zero_add, hp0, hp1, hp2, derivY, map_add, map_mul]
        have hX0 : evYX (K := K) (X 0) = X 0 ^ q := by simp [evYX, q]
        have hX1 : evYX (K := K) (X 1) = X 1 ^ q := by simp [evYX, q]
        have hX2 : evYX (K := K) (X 2) = X 2 ^ q := by simp [evYX, q]
        rw [hX0, hX1, hX2]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← map_sum, ← map_sum, ← map_sum, ← hQ_decomp]
      exact hYgrad
    have hsupp_lt : ∀ b' ∈ bSet, ∀ m ∈ (derivY (slicePoly b')).support,
        m 3 < p ∧ m 4 < p ∧ m 5 < p := by
      intro b' _ m hm
      have hslice_lt : ∀ s ∈ (slicePoly b').support, s 3 < p ∧ s 4 < p ∧ s 5 < p := by
        intro s hs
        have hne := MvPolynomial.mem_support_iff.mp hs
        simp only [slicePoly, coeff_sum, coeff_monomial] at hne
        obtain ⟨d, _, hd_eq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        split_ifs at hd_eq with heq
        · subst heq
          exact ⟨by simpa using Nat.mod_lt (d 0) (Fact.out : p.Prime).pos,
            by simpa using Nat.mod_lt (d 1) (Fact.out : p.Prime).pos,
            by simpa using Nat.mod_lt (d 2) (Fact.out : p.Prime).pos⟩
        · exact absurd rfl hd_eq
      have hterm_lt : ∀ (k0 k3 : Fin 6) (s : Fin 6 →₀ ℕ), k0.val < 3 →
          (X k0 * pderiv k3 (slicePoly b')).coeff s ≠ 0 →
          s 3 < p ∧ s 4 < p ∧ s 5 < p := by
        intro k0 k3 s hk0 hne
        rw [(slicePoly b').as_sum, map_sum, Finset.mul_sum, coeff_sum] at hne
        obtain ⟨t, ht, htn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have hlt := hslice_lt t ht
        rw [pderiv_monomial] at htn
        have hX : (X k0 : S6 K) = monomial (Finsupp.single k0 1) 1 := rfl
        rw [hX, monomial_mul, one_mul, coeff_monomial] at htn
        split_ifs at htn with heq
        · subst heq
          have hk03 : k0 ≠ 3 := fun h => by rw [h] at hk0; simp at hk0
          have hk04 : k0 ≠ 4 := fun h => by rw [h] at hk0; simp at hk0
          have hk05 : k0 ≠ 5 := fun h => by rw [h] at hk0; simp at hk0
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
            if_neg hk03, if_neg hk04, if_neg hk05]
          omega
        · exact absurd rfl htn
      have hne := MvPolynomial.mem_support_iff.mp hm
      simp only [derivY, coeff_add] at hne
      by_cases h0 : (X 0 * pderiv 3 (slicePoly b')).coeff m ≠ 0
      · exact hterm_lt 0 3 m (by decide) h0
      · by_cases h1 : (X 1 * pderiv 4 (slicePoly b')).coeff m ≠ 0
        · exact hterm_lt 1 4 m (by decide) h1
        · have h2 : (X 2 * pderiv 5 (slicePoly b')).coeff m ≠ 0 := by
            push Not at h0 h1; intro h2; apply hne; rw [h0, h1, h2]; ring
          exact hterm_lt 2 5 m (by decide) h2
    ext m
    rw [coeff_zero]
    by_cases hm : m ∈ (derivY (slicePoly b)).support
    · have hm_lt := hsupp_lt b hb m hm
      have hb_lt : ∀ j : Fin 3, b j < r := by
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hb
        intro j; exact Nat.mod_lt _ hr_pos
      let target : Fin 3 →₀ ℕ :=
        Finsupp.single 0 (m 3 + p * b 0 + q * m 0) +
        Finsupp.single 1 (m 4 + p * b 1 + q * m 1) +
        Finsupp.single 2 (m 5 + p * b 2 + q * m 2)
      have hc := congrArg (fun f : Poly3 K => f.coeff target) hsum_zero
      rw [coeff_zero, coeff_sum] at hc
      have hterm_coeff : ∀ b' ∈ bSet,
          (Wpow b' * evYX (derivY (slicePoly b'))).coeff target =
            if b' = b then (derivY (slicePoly b)).coeff m else 0 := by
        intro b' hb'
        have hb'_lt : ∀ j : Fin 3, b' j < r := by
          obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hb'
          intro j; exact Nat.mod_lt _ hr_pos
        rw [(derivY (slicePoly b')).as_sum, map_sum, Finset.mul_sum, coeff_sum]
        have hmon_c : ∀ s ∈ (derivY (slicePoly b')).support,
            (Wpow b' * evYX (monomial s ((derivY (slicePoly b')).coeff s))).coeff target =
              if b' = b ∧ s = m then (derivY (slicePoly b')).coeff s else 0 := by
          intro s hs
          have hs_lt := hsupp_lt b' hb' s hs
          rw [evYX_monomial]
          dsimp only [Wpow]
          rw [monomial_mul, one_mul, coeff_monomial]
          have hiff : (Finsupp.single 0 (p * b' 0) + Finsupp.single 1 (p * b' 1) + Finsupp.single 2 (p * b' 2) +
              (Finsupp.single 0 (s 3 + q * s 0) + Finsupp.single 1 (s 4 + q * s 1) + Finsupp.single 2 (s 5 + q * s 2)) = target) ↔
              (b' = b ∧ s = m) := by
            constructor
            · intro heq
              have hcoord : ∀ j : Fin 3,
                  s ⟨j.val + 3, by omega⟩ + p * b' j + q * s ⟨j.val, by omega⟩ =
                  m ⟨j.val + 3, by omega⟩ + p * b j + q * m ⟨j.val, by omega⟩ := by
                intro j
                fin_cases j
                · change s 3 + p * b' 0 + q * s 0 = m 3 + p * b 0 + q * m 0
                  have hj := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq; simp [target] at hj; omega
                · change s 4 + p * b' 1 + q * s 1 = m 4 + p * b 1 + q * m 1
                  have hj := congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq; simp [target] at hj; omega
                · change s 5 + p * b' 2 + q * s 2 = m 5 + p * b 2 + q * m 2
                  have hj := congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq; simp [target] at hj; omega
              have hres_eq : ∀ j : Fin 3, s ⟨j.val + 3, by omega⟩ = m ⟨j.val + 3, by omega⟩ := by
                intro j
                have hj := congrArg (· % p) (hcoord j)
                have hsj : s ⟨j.val + 3, by omega⟩ < p := by fin_cases j <;> [exact hs_lt.1; exact hs_lt.2.1; exact hs_lt.2.2]
                have hmj : m ⟨j.val + 3, by omega⟩ < p := by fin_cases j <;> [exact hm_lt.1; exact hm_lt.2.1; exact hm_lt.2.2]
                have hL : (s ⟨j.val + 3, by omega⟩ + p * b' j + q * s ⟨j.val, by omega⟩) % p =
                    s ⟨j.val + 3, by omega⟩ := by
                  rw [← hpr, show s ⟨j.val + 3, by omega⟩ + p * b' j + p * r * s ⟨j.val, by omega⟩ =
                    p * (b' j + r * s ⟨j.val, by omega⟩) + s ⟨j.val + 3, by omega⟩ by ring,
                    Nat.mul_add_mod, Nat.mod_eq_of_lt hsj]
                have hR : (m ⟨j.val + 3, by omega⟩ + p * b j + q * m ⟨j.val, by omega⟩) % p =
                    m ⟨j.val + 3, by omega⟩ := by
                  rw [← hpr, show m ⟨j.val + 3, by omega⟩ + p * b j + p * r * m ⟨j.val, by omega⟩ =
                    p * (b j + r * m ⟨j.val, by omega⟩) + m ⟨j.val + 3, by omega⟩ by ring,
                    Nat.mul_add_mod, Nat.mod_eq_of_lt hmj]
                rw [hL, hR] at hj; exact hj
              have hbq_eq : ∀ j : Fin 3, b' j = b j ∧ s ⟨j.val, by omega⟩ = m ⟨j.val, by omega⟩ := by
                intro j
                have h1 : b' j + r * s ⟨j.val, by omega⟩ = b j + r * m ⟨j.val, by omega⟩ := by
                  have hc1 := hcoord j; rw [hres_eq j] at hc1
                  have hp0 : 0 < p := (Fact.out : p.Prime).pos
                  nlinarith [hpr]
                have hmod := congrArg (· % r) h1
                rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
                  Nat.mod_eq_of_lt (hb'_lt j), Nat.mod_eq_of_lt (hb_lt j)] at hmod
                exact ⟨hmod, by nlinarith [h1, hmod, hr_pos]⟩
              refine ⟨funext (fun j => (hbq_eq j).1), ?_⟩
              ext i
              fin_cases i
              · exact (hbq_eq 0).2
              · exact (hbq_eq 1).2
              · exact (hbq_eq 2).2
              · exact hres_eq 0
              · exact hres_eq 1
              · exact hres_eq 2
            · rintro ⟨rfl, rfl⟩
              ext j; fin_cases j <;> simp [target] <;> ring
          exact if_congr hiff rfl rfl
        rw [Finset.sum_congr rfl hmon_c]
        by_cases hbb : b' = b
        · subst hbb
          simp only [true_and, Finset.sum_ite_eq', if_pos hm, if_true]
        · simp [hbb]
      rw [Finset.sum_congr rfl hterm_coeff, Finset.sum_ite_eq', if_pos hb] at hc
      exact hc
    · exact MvPolynomial.notMem_support_iff.mp hm
  have hslice_lift : ∀ b ∈ bSet, ∃ B : R6 K,
      (∀ s ∈ B.support, s 3 + s 4 + s 5 = p - 2 ∧
        q * (s 0 + s 1 + s 2) + p * (b 0 + b 1 + b 2) = D) ∧
      phiCross B = slicePoly b := by
    intro b hb
    have hslice_props : ∀ m ∈ (slicePoly b).support,
        m 3 + m 4 + m 5 = p - 2 ∧
        q * (m 0 + m 1 + m 2) + p * (b 0 + b 1 + b 2) = (p - 2) * q + D := by
      intro m hm
      have hne := MvPolynomial.mem_support_iff.mp hm
      simp only [slicePoly, coeff_sum, coeff_monomial] at hne
      obtain ⟨d, hd, hdn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      split_ifs at hdn with heq
      · have hdQ : d ∈ Q.support := (Finset.mem_filter.mp hd).1
        have hdb : bKey d = b := (Finset.mem_filter.mp hd).2
        have hrm := hres d hdQ
        have hdeg : d 0 + d 1 + d 2 = (p - 2) * (q + 1) + D := by
          have h1 : d.degree = (p - 2) * (q + 1) + D := by
            by_contra hne'; exact (MvPolynomial.mem_support_iff.mp hdQ) (hQhom.coeff_eq_zero hne')
          rw [← finsupp_degree_fin3]; exact h1
        have hr0 := hd_recon d 0
        have hr1 := hd_recon d 1
        have hr2 := hd_recon d 2
        rw [hdb] at hr0 hr1 hr2
        have hm0 : m 0 = d 0 / q := by rw [← heq]; simp
        have hm1 : m 1 = d 1 / q := by rw [← heq]; simp
        have hm2 : m 2 = d 2 / q := by rw [← heq]; simp
        have hm3 : m 3 = d 0 % p := by rw [← heq]; simp
        have hm4 : m 4 = d 1 % p := by rw [← heq]; simp
        have hm5 : m 5 = d 2 % p := by rw [← heq]; simp
        rw [hm0, hm1, hm2, hm3, hm4, hm5]
        refine ⟨hrm, ?_⟩
        linarith
      · exact absurd rfl hdn
    obtain ⟨B0, hB0⟩ := mem_range_phiCross_of_derivY_eq_zero (K := K) (p := p)
      (n := p - 2) (by omega) (fun m hm => (hslice_props m hm).1) (hderivY_zero b hb)
    let good (s : Fin 6 →₀ ℕ) : Prop :=
      s 3 + s 4 + s 5 = p - 2 ∧ q * (s 0 + s 1 + s 2) + p * (b 0 + b 1 + b 2) = D
    let B : R6 K := ∑ s ∈ B0.support.filter good, monomial s (B0.coeff s)
    have hB_supp : ∀ s ∈ B.support, good s := by
      intro s hs
      have hne := MvPolynomial.mem_support_iff.mp hs
      simp only [B, coeff_sum, coeff_monomial] at hne
      obtain ⟨t, ht, htn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      split_ifs at htn with heq
      · subst heq; exact (Finset.mem_filter.mp ht).2
      · exact absurd rfl htn
    have hphi_B : phiCross B = slicePoly b := by
      ext m
      by_cases hm : m ∈ (slicePoly b).support
      · have ⟨hm1, hm2⟩ := hslice_props m hm
        rw [hB0, B0.as_sum, map_sum, coeff_sum]
        simp only [map_sum, coeff_sum]
        rw [← Finset.sum_subset (Finset.filter_subset good B0.support)]
        intro s hs hnot
        by_contra hne
        have ⟨hx, hy⟩ := phiCross_bideg s (B0.coeff s) m hne
        apply hnot
        refine Finset.mem_filter.mpr ⟨hs, ?_, ?_⟩
        · omega
        · have h1 : s 3 + s 4 + s 5 = p - 2 := by omega
          rw [hy, h1, mul_add, mul_comm q (p - 2)] at hm2
          omega
      · rw [MvPolynomial.notMem_support_iff.mp hm]
        simp only [B, map_sum, coeff_sum]
        by_cases hmg : m 3 + m 4 + m 5 = p - 2 ∧
            q * (m 0 + m 1 + m 2) + p * (b 0 + b 1 + b 2) = (p - 2) * q + D
        · have hall := congrArg (fun f : S6 K => f.coeff m) hB0
          rw [MvPolynomial.notMem_support_iff.mp hm] at hall
          rw [B0.as_sum, map_sum, coeff_sum] at hall
          rw [hall]
          apply Finset.sum_subset (Finset.filter_subset good B0.support)
          intro s hs hnot
          by_contra hne
          have ⟨hx, hy⟩ := phiCross_bideg s (B0.coeff s) m hne
          have h1 : s 3 + s 4 + s 5 = p - 2 := by omega
          have h2 := hmg.2
          rw [hy, h1, mul_add, mul_comm q (p - 2)] at h2
          exact hnot (Finset.mem_filter.mpr ⟨hs, h1, by omega⟩)
        · apply Finset.sum_eq_zero
          intro s hs
          have hgs := (Finset.mem_filter.mp hs).2
          by_contra hne
          have ⟨hx, hy⟩ := phiCross_bideg s (B0.coeff s) m hne
          have h1 : m 3 + m 4 + m 5 = p - 2 := by omega
          have h2 : q * (m 0 + m 1 + m 2) + p * (b 0 + b 1 + b 2) = (p - 2) * q + D := by
            rw [hy, hgs.1, mul_add, mul_comm q (p - 2)]
            have := hgs.2
            omega
          exact hmg ⟨h1, h2⟩
    exact ⟨B, hB_supp, hphi_B⟩
  choose Bfun hBprops using hslice_lift
  let W6 (b : Fin 3 → ℕ) : R6 K :=
    monomial (Finsupp.single 0 (p * b 0) + Finsupp.single 1 (p * b 1) + Finsupp.single 2 (p * b 2)) 1
  let L : R6 K := ∑ b ∈ bSet, if hb : b ∈ bSet then W6 b * liftYtoXq (Bfun b hb) else 0
  refine ⟨L, ?_, ?_⟩
  · intro m hm
    have hne := MvPolynomial.mem_support_iff.mp hm
    simp only [L, coeff_sum] at hne
    obtain ⟨b, hb, hbn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [dif_pos hb, (Bfun b hb).as_sum, map_sum, Finset.mul_sum, coeff_sum] at hbn
    obtain ⟨s, hs, hsn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbn
    have ⟨hsZ, hsD⟩ := (hBprops b hb).1 s hs
    rw [liftYtoXq_monomial] at hsn
    dsimp only [W6] at hsn
    rw [monomial_mul, one_mul, coeff_monomial] at hsn
    split_ifs at hsn with heq
    · have h0 : m 0 = p * b 0 + q * s 0 := by rw [← heq]; simp [q]
      have h1 : m 1 = p * b 1 + q * s 1 := by rw [← heq]; simp [q]
      have h2 : m 2 = p * b 2 + q * s 2 := by rw [← heq]; simp [q]
      have h3 : m 3 = s 3 := by rw [← heq]; simp
      have h4 : m 4 = s 4 := by rw [← heq]; simp
      have h5 : m 5 = s 5 := by rw [← heq]; simp
      rw [h0, h1, h2, h3, h4, h5]
      refine ⟨by omega,
        dvd_add (dvd_mul_right p _) (dvd_mul_of_dvd_left hqp _),
        dvd_add (dvd_mul_right p _) (dvd_mul_of_dvd_left hqp _),
        dvd_add (dvd_mul_right p _) (dvd_mul_of_dvd_left hqp _),
        by linarith⟩
    · exact absurd rfl hsn
  · have hW6 : ∀ b : Fin 3 → ℕ, evalXZ (W6 b) = Wpow b := by
      intro b
      dsimp only [W6, Wpow]
      rw [evalXZ, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_six]
      simp [X_pow_eq_monomial, monomial_mul]
    rw [hQ_decomp, map_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [dif_pos hb, map_mul, hW6, evalXZ_liftYtoXq, (hBprops b hb).2]

end

end SyzygyCore

end Gnomon.TwoSigns
