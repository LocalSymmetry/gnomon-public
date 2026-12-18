import Std

namespace Orbit

/- For an a-subset X, g j sums the signed weights at substitution
   distance j from X. Aggregate the lowering rows by that distance. -/
def Shells (a : Nat) (g : Nat → Int) : Prop :=
  ∀ j, j < a → ((a : Int) - j) * g j + ((j : Int)+1) * g (j+1) = 0

theorem allNonzero {a : Nat} {g : Nat → Int}
    (hg : Shells a g) (start : g 0 ≠ 0) :
    ∀ j, j ≤ a → g j ≠ 0 := by
  intro j
  induction j with
  | zero => exact fun _ => start
  | succ j ih =>
    intro hj hz
    have eq := hg j (by omega)
    rw [hz, Int.mul_zero, Int.add_zero] at eq
    exact ih (by omega) ((Int.mul_eq_zero.mp eq).resolve_left (by omega))

theorem dominance {a b : Nat} {g : Nat → Int}
    (hg : Shells a g) (start : g 0 ≠ 0)
    (support : ∀ j, b < j → g j = 0) : a ≤ b := by
  have ne := allNonzero hg start a (by omega)
  by_cases h : b < a
  · exact False.elim (ne (support a h))
  · omega

def fact : Nat → Int
  | 0 => 1
  | j+1 => ((j : Int)+1) * fact j

theorem fact_ne (j : Nat) : fact j ≠ 0 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [fact]
    intro h
    exact ih ((Int.mul_eq_zero.mp h).resolve_left (by omega))

theorem shellsFormula {a : Nat} {g : Nat → Int} (hg : Shells a g) :
    ∀ j, j ≤ a → fact j * fact (a-j) * g j = (-1 : Int)^j * fact a * g 0 := by
  intro j
  induction j with
  | zero => simp [fact]
  | succ j ih =>
    intro hj
    have e := hg j (by omega)
    have t : ((j : Int)+1) * g (j+1) = -1 * (((a : Int) - j) * g j) := by
      rw [Int.neg_one_mul]; omega
    have h : fact (a-j) = ((a : Int)-j) * fact (a-(j+1)) := by
      have eq : a - j = (a - (j+1)) + 1 := by omega
      rw [eq, fact]
      congr 1
      omega
    calc
      _ = (fact j * fact (a-(j+1))) * (((j : Int)+1) * g (j+1)) := by
          rw [fact]; ac_rfl
      _ = -1 * (fact j * fact (a-j) * g j) := by
          rw [t, h]; ac_rfl
      _ = _ := by rw [ih (by omega), Int.pow_succ]; ac_rfl

theorem complementSign {a : Nat} {g : Nat → Int} (hg : Shells a g) :
    g a = (-1 : Int)^a * g 0 := by
  have e := shellsFormula hg a (by omega)
  rw [Nat.sub_self, fact, Int.mul_one] at e
  have eq : fact a * (g a - (-1 : Int)^a * g 0) = 0 := by
    rw [Int.mul_sub, e]
    have h : (-1 : Int)^a * fact a * g 0 = fact a * ((-1 : Int)^a * g 0) := by ac_rfl
    rw [h, Int.sub_self]
  have endeq := (Int.mul_eq_zero.mp eq).resolve_left (fact_ne a)
  omega

#print axioms dominance
#print axioms complementSign
end Orbit
