import Init
/-!
Polynomial identities behind the fixed-margin controller. The variables
are partial derivatives or coordinates, not automatic derivatives of an
Ouro implementation. Clearing denominators allows arbitrary commutative
rings. The analytic use requires a nonzero margin response.
-/
namespace Composition.Control
open Lean.Grind Std
variable {R : Type} [CommRing R]

def det (ms mi as_ ai : R) := ms*ai - as_*mi

-- A feasible change of final strength ds restores the margin to first order.
theorem compensated (ms mi as_ ai ds : R) (cancel : mi + ms*ds = 0) :
    ms*(ai + as_*ds) = det ms mi as_ ai := by
  have h : as_ * (mi+ms*ds) = 0 := by rw [cancel]; grind
  simp [det]
  grind

-- Write the pulse as s*b. Both derivatives with respect to the earlier
-- gate contain a term proportional to s*db. Those terms cancel exactly.
theorem readDropsOut (mp mi ap ai b s db : R) :
    det (mp*b) (mi+mp*s*db) (ap*b) (ai+ap*s*db) =
      b * det mp mi ap ai := by
  simp [det]
  grind

-- Adding any function of the restored contrast to the objective has
-- no effect on the reduced gradient. z is its scalar derivative.
theorem marginTermDropsOut (ms mi as_ ai z : R) :
    det ms mi (as_+z*ms) (ai+z*mi) = det ms mi as_ ai := by
  simp [det]
  grind

-- If every sensed motion is a multiple of the last actuator, it
-- contributes no new direction after compensation.
theorem redundant (ms as_ k : R) : det ms (k*ms) as_ (k*as_) = 0 := by
  simp [det]
  grind

-- A second output direction (slope r for the margin, h for the mass)
-- remains available after cancelling the contribution from the first.
theorem splitDirection (ms as_ i j r h : R) :
    det ms (ms*i+r*j) as_ (as_*i+h*j) = j * det ms r as_ h := by
  simp [det]
  grind

-- Pairs of keys see opposite signed terms in a log-loss change.
theorem sameCost (b₁ b₂ x₁ x₂ k : R) (same : x₁=x₂) :
    (b₁ - k*x₁) - (b₂ - k*x₂) = b₁ - b₂ := by
  rw [same]
  grind

#print axioms compensated
#print axioms readDropsOut
#print axioms marginTermDropsOut
#print axioms redundant
#print axioms splitDirection
#print axioms sameCost
end Composition.Control
