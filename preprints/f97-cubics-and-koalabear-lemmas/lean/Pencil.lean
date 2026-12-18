import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Polynomial


namespace Gnomon.Pencil
variable {K : Type} [Field K]

/-- The derivative hypotheses hold for cubes in characteristic three. -/
theorem fixed_form (D : ℕ) (u v : K[X])
    (hu : derivative u = 0) (hv : derivative v = 0)
    (hne : u ≠ 0 ∨ v ≠ 0) (du : u.natDegree ≤ D) (dv : v.natDegree ≤ D) :
    X * u - v ≠ 0 ∧ (X * u - v).natDegree ≤ D + 1 := by
  constructor
  · intro h
    have ht := congrArg (fun f : K[X] => derivative f) (sub_eq_zero.mp h)
    change derivative (X*u) = derivative v at ht
    have hzero : u = 0 := by simpa only [derivative_mul, derivative_X, hu, hv,
      one_mul, mul_zero, add_zero] using ht
    have hvzero : v = 0 := by simpa [hzero] using (sub_eq_zero.mp h).symm
    exact hne.elim (fun hn => hn hzero) (fun hn => hn hvzero)
  · refine (natDegree_sub_le _ _).trans (max_le ?_ (dv.trans (Nat.le_succ _)))
    have hx : (X*u).natDegree ≤ (X : K[X]).natDegree + u.natDegree := natDegree_mul_le
    rw [natDegree_X] at hx
    omega

/-- Use a chart over an extension field so all q+1 directions are finite.
    B records directions with a second negative and A is the positive class. -/
theorem ternary [DecidableEq K] {α : Type} (q D b : ℕ) (L B : Finset K)
    (A : Finset α) (join : α → K) (u v : K[X])
    (hu : derivative u = 0) (hv : derivative v = 0)
    (hne : u ≠ 0 ∨ v ≠ 0) (du : u.natDegree ≤ D) (dv : v.natDegree ≤ D)
    (hL : L.card = q+1) (hD : D + 2*q + 3 = A.card + 2*b)
    (rootsB : ∀ t ∈ B, (X*u-v).IsRoot t) (cover : L ⊆ B ∪ A.image join) :
    3*(q+1) ≤ 2*(A.card+b) ∧
    (3*(q+1) = 2*(A.card+b) →
      B.card = D+1 ∧ Set.InjOn join (↑A : Set α) ∧ Disjoint B (A.image join)) := by
  classical
  obtain ⟨hn, hdeg⟩ := fixed_form D u v hu hv hne du dv
  have hsub : B ⊆ (X*u-v).roots.toFinset := by
    intro t ht
    exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (rootsB t ht))
  have hc := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg))
  have hcvr := Finset.card_le_card cover
  have hu' := Finset.card_union_add_card_inter B (A.image join)
  have hi : (A.image join).card ≤ A.card := Finset.card_image_le
  constructor
  · omega
  · intro he
    refine ⟨by omega, Finset.card_image_iff.mp (by omega), ?_⟩
    apply Finset.disjoint_iff_inter_eq_empty.mpr
    exact Finset.card_eq_zero.mp (by omega)

#print axioms fixed_form
#print axioms ternary
end Gnomon.Pencil
