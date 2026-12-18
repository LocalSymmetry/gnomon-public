/-
Copyright (c) 2026 Vör / Gnomon Project. All rights reserved.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivariant Nullspace Parameterization and BLUE Orthogonality Barrier

Formalizes Theorems `N.3`, `N.4`, and `N.5` from the Gnomon construction suite:
- `equivariant_iff_residual_factorization` (`N.3–N.4`): Complete characterization of
  translation-equivariant predictors `f (y + F a) = f y + c a` as `f y = w0 y + g (R y)`.
- `residual_invariance` (`N.4` corollary): Exact equivariance whenever `R ∘ F = 0` and `w0 ∘ F = c`.
- `blue_orthogonality_barrier` / `blue_orthogonality_barrier_strict` / `mse_converse_improvement`
  (`N.5`): Exact Pythagorean MSE barrier under orthogonality and exact strict MSE improvement
  whenever the residual correction correlates with the base error.
-/

namespace Vor.Gnomon.EquivariantNullspace

open scoped BigOperators

section Equivariance

variable {A Y Z : Type*}
  [AddCommGroup A] [Module ℝ A]
  [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z]

/-- Theorem `N.4` (Sufficiency / Residual Invariance):
If `R ∘ F = 0` and `w0 ∘ F = c`, then for every nonlinear residual corrector `g : Z → ℝ`,
the composite predictor `y ↦ w0 y + g (R y)` is exactly translation-equivariant along `F`
with slope `c`. -/
theorem residual_invariance
    (F : A →ₗ[ℝ] Y) (c : A →ₗ[ℝ] ℝ) (w0 : Y →ₗ[ℝ] ℝ) (R : Y →ₗ[ℝ] Z)
    (hw0 : w0.comp F = c) (hRF : R.comp F = 0)
    (g : Z → ℝ) (y : Y) (a : A) :
    w0 (y + F a) + g (R (y + F a)) = (w0 y + g (R y)) + c a := by
  have hw0a : w0 (F a) = c a := by
    have h := LinearMap.congr_fun hw0 a
    simpa [LinearMap.comp_apply] using h
  have hRFa : R (F a) = 0 := by
    have h := LinearMap.congr_fun hRF a
    simpa [LinearMap.comp_apply] using h
  rw [map_add, map_add, hw0a, hRFa, add_zero]
  ring

/-- Corollary of `N.4` phrased for a named predictor `f` factored as `f y = w0 y + g (R y)`. -/
theorem residual_invariance_of_eq
    (F : A →ₗ[ℝ] Y) (c : A →ₗ[ℝ] ℝ) (w0 : Y →ₗ[ℝ] ℝ) (R : Y →ₗ[ℝ] Z)
    (hw0 : w0.comp F = c) (hRF : R.comp F = 0)
    (f : Y → ℝ) (g : Z → ℝ) (hf : ∀ y, f y = w0 y + g (R y)) :
    ∀ y a, f (y + F a) = f y + c a := by
  intro y a
  rw [hf (y + F a), hf y]
  exact residual_invariance F c w0 R hw0 hRF g y a

/-- Theorems `N.3–N.4` (Complete Nonlinear Equivariant Parameterization):
Given `w0 ∘ F = c` and a residual projection `R : Y →ₗ[ℝ] Z` with `ker R = range F`,
an arbitrary (possibly nonlinear) predictor `f : Y → ℝ` satisfies exact translation
equivariance `f (y + F a) = f y + c a` for all `y, a` if and only if there exists
`g : Z → ℝ` such that `f y = w0 y + g (R y)` for all `y`. -/
theorem equivariant_iff_residual_factorization
    (F : A →ₗ[ℝ] Y) (c : A →ₗ[ℝ] ℝ) (w0 : Y →ₗ[ℝ] ℝ) (R : Y →ₗ[ℝ] Z)
    (hw0 : w0.comp F = c) (hker : LinearMap.ker R = LinearMap.range F)
    (f : Y → ℝ) :
    (∀ y a, f (y + F a) = f y + c a) ↔ ∃ g : Z → ℝ, ∀ y, f y = w0 y + g (R y) := by
  constructor
  · intro hf
    classical
    have hdiff : ∀ y₁ y₂ : Y, R y₁ = R y₂ → f y₁ - w0 y₁ = f y₂ - w0 y₂ := by
      intro y₁ y₂ hR
      have hmem : y₁ - y₂ ∈ LinearMap.range F := by
        rw [← hker, LinearMap.mem_ker, map_sub, hR, sub_self]
      rcases hmem with ⟨a, ha⟩
      have hy : y₁ = y₂ + F a := by
        rw [ha]
        abel
      have hw0a : w0 (F a) = c a := by
        have h := LinearMap.congr_fun hw0 a
        simpa [LinearMap.comp_apply] using h
      rw [hy, hf y₂ a, map_add, hw0a]
      ring
    refine ⟨fun z ↦ if h : ∃ y : Y, R y = z then f (Classical.choose h) - w0 (Classical.choose h)
      else 0, ?_⟩
    intro y
    have hex : ∃ y' : Y, R y' = R y := ⟨y, rfl⟩
    dsimp only
    rw [dif_pos hex]
    have hEq := hdiff (Classical.choose hex) y (Classical.choose_spec hex)
    linarith
  · rintro ⟨g, hg⟩
    have hRF : R.comp F = 0 := by
      ext a
      have hmem : F a ∈ LinearMap.ker R := by
        rw [hker]
        exact ⟨a, rfl⟩
      simpa [LinearMap.comp_apply] using hmem
    exact residual_invariance_of_eq F c w0 R hw0 hRF f g hg

end Equivariance

section BlueBarrier

variable {Ω : Type*} [Fintype Ω]

/-- Exact algebraic MSE expansion for any weighted finite expectation. -/
lemma mse_expand (p e0 h : Ω → ℝ) (t : ℝ) :
    ∑ ω : Ω, p ω * (e0 ω + t * h ω) ^ 2 =
      (∑ ω : Ω, p ω * (e0 ω) ^ 2) +
      2 * t * (∑ ω : Ω, p ω * e0 ω * h ω) +
      t ^ 2 * (∑ ω : Ω, p ω * (h ω) ^ 2) := by
  have hpoint : ∀ ω : Ω,
      p ω * (e0 ω + t * h ω) ^ 2 =
        p ω * (e0 ω) ^ 2 + (2 * t) * (p ω * e0 ω * h ω) + t ^ 2 * (p ω * (h ω) ^ 2) := by
    intro ω
    ring
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Theorem `N.5` (Pythagorean MSE Decomposition under Orthogonality):
If the residual correction `h` is orthogonal to the base error `e0` under weights `p`,
then the MSE decomposes additively with zero cross-term. -/
theorem mse_pythagorean
    (p e0 h : Ω → ℝ) (horth : ∑ ω : Ω, p ω * e0 ω * h ω = 0) :
    ∑ ω : Ω, p ω * (e0 ω + h ω) ^ 2 =
      (∑ ω : Ω, p ω * (e0 ω) ^ 2) + (∑ ω : Ω, p ω * (h ω) ^ 2) := by
  have h1 := mse_expand p e0 h 1
  simp only [one_mul, one_pow, horth, mul_zero, add_zero] at h1
  exact h1

/-- Theorem `N.5` (BLUE Orthogonality Barrier):
Under non-negative weights `p` and orthogonality `∑ ω, p ω * e0 ω * h ω = 0`,
no residual correction `h` can reduce MSE below the base error `e0`. -/
theorem blue_orthogonality_barrier
    (p e0 h : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (horth : ∑ ω : Ω, p ω * e0 ω * h ω = 0) :
    ∑ ω : Ω, p ω * (e0 ω) ^ 2 ≤ ∑ ω : Ω, p ω * (e0 ω + h ω) ^ 2 := by
  rw [mse_pythagorean p e0 h horth]
  have hnonneg : 0 ≤ ∑ ω : Ω, p ω * (h ω) ^ 2 :=
    Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hp ω) (sq_nonneg (h ω))
  linarith

/-- Theorem `N.5` (Strict BLUE Orthogonality Barrier):
Under non-negative weights `p` and orthogonality `∑ ω, p ω * e0 ω * h ω = 0`,
any correction `h` that is nonzero on a point of positive weight strictly increases MSE. -/
theorem blue_orthogonality_barrier_strict
    (p e0 h : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (horth : ∑ ω : Ω, p ω * e0 ω * h ω = 0)
    (hsupp : ∃ ω : Ω, 0 < p ω ∧ h ω ≠ 0) :
    ∑ ω : Ω, p ω * (e0 ω) ^ 2 < ∑ ω : Ω, p ω * (e0 ω + h ω) ^ 2 := by
  rw [mse_pythagorean p e0 h horth]
  rcases hsupp with ⟨ω0, hp0, hh0⟩
  have hpos : 0 < ∑ ω : Ω, p ω * (h ω) ^ 2 :=
    Finset.sum_pos' (fun ω _ ↦ mul_nonneg (hp ω) (sq_nonneg (h ω)))
      ⟨ω0, Finset.mem_univ ω0, mul_pos hp0 (sq_pos_of_ne_zero hh0)⟩
  linarith

/-- Theorem `N.5` (Converse Exact Improvement Identity):
Whenever `h` has nonzero weighted covariance with `e0` and positive weighted second moment,
the optimal linear step `t* = -(∑ p e0 h) / (∑ p h^2)` achieves exact risk reduction
`(∑ p e0 h)^2 / (∑ p h^2)`. -/
theorem mse_converse_improvement_eq
    (p e0 h : Ω → ℝ) (hvar : 0 < ∑ ω : Ω, p ω * (h ω) ^ 2) :
    let cov := ∑ ω : Ω, p ω * e0 ω * h ω
    let var := ∑ ω : Ω, p ω * (h ω) ^ 2
    let t := -cov / var
    ∑ ω : Ω, p ω * (e0 ω + t * h ω) ^ 2 =
      (∑ ω : Ω, p ω * (e0 ω) ^ 2) - cov ^ 2 / var := by
  intro cov var t
  have hvar_ne : var ≠ 0 := ne_of_gt hvar
  rw [mse_expand p e0 h t]
  change (∑ ω : Ω, p ω * (e0 ω) ^ 2) + 2 * (-cov / var) * cov + (-cov / var) ^ 2 * var =
    (∑ ω : Ω, p ω * (e0 ω) ^ 2) - cov ^ 2 / var
  field_simp [hvar_ne]
  ring

/-- Theorem `N.5` (Converse Strict MSE Improvement):
If `∑ p e0 h ≠ 0` and `∑ p h^2 > 0`, then `t* = -(∑ p e0 h) / (∑ p h^2)` strictly reduces
MSE below the base error `e0`. -/
theorem mse_converse_improvement_strict
    (p e0 h : Ω → ℝ)
    (hcov : ∑ ω : Ω, p ω * e0 ω * h ω ≠ 0)
    (hvar : 0 < ∑ ω : Ω, p ω * (h ω) ^ 2) :
    let t := -(∑ ω : Ω, p ω * e0 ω * h ω) / (∑ ω : Ω, p ω * (h ω) ^ 2)
    ∑ ω : Ω, p ω * (e0 ω + t * h ω) ^ 2 < ∑ ω : Ω, p ω * (e0 ω) ^ 2 := by
  intro t
  rw [mse_converse_improvement_eq p e0 h hvar]
  have hdrop : 0 < (∑ ω : Ω, p ω * e0 ω * h ω) ^ 2 / (∑ ω : Ω, p ω * (h ω) ^ 2) :=
    div_pos (sq_pos_of_ne_zero hcov) hvar
  linarith

end BlueBarrier

end Vor.Gnomon.EquivariantNullspace
