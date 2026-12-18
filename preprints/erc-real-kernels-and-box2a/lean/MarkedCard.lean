import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Ring

/-!
The algebra of the marked-card test. A label q is read on the unmarked
card. A statistic h depends on the missing pair. An edge-deck application
must separately prove that the displayed moments are legal.
-/

namespace MarkedCard
open Finset
variable {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Transfer a pointwise fit from two equal moments. No degree bound
on q squared is needed, since the card label is common. -/
theorem transfer (s : Finset ι) (h h' q : ι → K)
    (energy : ∑ i ∈ s, (h i)^2 = ∑ i ∈ s, (h' i)^2)
    (mixed : ∑ i ∈ s, h i * q i = ∑ i ∈ s, h' i * q i)
    (fit : ∀ i ∈ s, h i = q i) :
    ∀ i ∈ s, h' i = q i := by
  have hz : ∑ i ∈ s, (h' i - q i)^2 = 0 := by
    calc
      _ = ∑ i ∈ s, ((h' i)^2 - 2 * (h' i * q i) + (q i)^2) := by
        apply sum_congr rfl
        intros
        ring
      _ = ∑ i ∈ s, ((h i)^2 - 2 * (h i * q i) + (q i)^2) := by
        simp only [two_mul, sum_add_distrib, sum_sub_distrib, energy, mixed]
      _ = 0 := by
        apply sum_eq_zero
        intro i hi
        rw [fit i hi]
        ring
  intro i hi
  have hi0 := (sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ s) => sq_nonneg (h' j - q j))).mp hz i hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi0)

/-- A different separator can be used for each alternative. -/
theorem force_site {α : Type*} (s : Finset ι) (a : ι) (ha : a ∈ s)
    (h h' q : α → ι → K) (good : Prop)
    (energy : ∀ t, ∑ i ∈ s, (h t i)^2 = ∑ i ∈ s, (h' t i)^2)
    (mixed : ∀ t, ∑ i ∈ s, h t i * q t i = ∑ i ∈ s, h' t i * q t i)
    (fit : ∀ t, ∀ i ∈ s, h t i = q t i)
    (witness : ¬good → ∃ t, h' t a ≠ q t a) : good := by
  by_contra hn
  obtain ⟨t,ht⟩ := witness hn
  exact ht (transfer s (h t) (h' t) (q t) (energy t) (mixed t) (fit t) a ha)
end MarkedCard

#print axioms MarkedCard.transfer
#print axioms MarkedCard.force_site
