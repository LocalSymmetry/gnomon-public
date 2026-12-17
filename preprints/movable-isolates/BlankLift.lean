import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Lifting simultaneous deletion sums from words blank at one position

Extend a fixed-content array by zero to all words. The alphabet consists
of occupied roles wrapped in some, and a blank denoted by none.
-/

namespace Gnomon.Movable

variable {X C A M : Type*} [Fintype X] [DecidableEq X]
  [AddCommMonoid M]

/-- All one-letter erasures have zero total weight at each output word. -/
def Silent (g : (X → Option C) → M) : Prop :=
  ∀ (w : X → Option C) (c : C),
    (∑ j : X, if w j = none then g (Function.update w j (some c)) else 0) = 0

/-- A silent array is determined by its restriction to words blank at x. -/
theorem blank_zero (x : X) (g : (X → Option C) → M)
    (hg : Silent g) (hb : ∀ w, w x = none → g w = 0) (w : X → Option C) :
    g w = 0 := by
  cases hw : w x with
  | none => exact hb w hw
  | some c =>
    let v := Function.update w x none
    have hx : v x = none := by simp [v]
    have restore : Function.update v x (some c) = w := by
      funext i
      by_cases h : i = x
      · subst i
        simp [hw]
      · simp [v, h]
    have row := hg v c
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)] at row
    · simpa only [if_pos hx, restore] using row
    · intro j _ hj
      split
      · apply hb
        simpa only [Function.update_of_ne (Ne.symm hj)] using hx
      · rfl

/-- An outer card gives a finite set of possible completions. If each
    completion obeys the inner erasure equations, then the outer card
    sum need only be checked on words blank at the designated position. -/
theorem lift_card (x : X) (s : Finset A) (g : A → (X → Option C) → M)
    (hg : ∀ a ∈ s, Silent (g a))
    (hb : ∀ w, w x = none → (∑ a ∈ s, g a w) = 0)
    (w : X → Option C) : (∑ a ∈ s, g a w) = 0 := by
  apply blank_zero x (fun v => ∑ a ∈ s, g a v) _ hb w
  intro v c
  calc
    _ = ∑ j : X, ∑ a ∈ s,
          if v j = none then g a (Function.update v j (some c)) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : v j = none <;> simp [h]
    _ = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero (fun a ha => hg a ha v c)

#print axioms blank_zero
#print axioms lift_card

end Gnomon.Movable
