/- The two counting steps, after the geometric pencil bounds.
   Lean core only. Variables are signed integers to keep subtractions exact. -/
namespace Gnomon.Pencil

def cap (p q D x : Int) : Prop := q + 1 ≤ x + D + p - 2

/-- Two different opposite pairs give four disjoint classes.
    Each cap is the degree bound for the tangent contraction at a -1 point. -/
theorem excludeFour (p q h d x y z w D E F G : Int)
    (hp : 3 ≤ p) (hsize : p ≤ h) (hq : q = (p-1)*h + p)
    (hd : d ≤ 2*q - h) (hs : x+y+z+w ≤ d)
    (hxy : D+E = p*d - 2*(p-1)*q - 2*p)
    (hzw : F+G = p*d - 2*(p-1)*q - 2*p)
    (hx : cap p q D x) (hy : cap p q E y)
    (hz : cap p q F z) (hw : cap p q G w) : False := by
  unfold cap at *
  have hup := Int.mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*p+1 by omega)
  have hlow : 4*p*q + 12 ≤ (2*p+1)*d := by grind
  have heq : (2*p+1)*(2*q-h) = 4*p*q + 2*p - 3*h := by grind
  omega

/-- Multiplicity p-2 forces the distance. At equality there is no slack
    in the number of crossings m or in the positive directions u. -/
theorem distance (p q h a b D m u : Int)
    (hp : 3 ≤ p) (hq : q = (p-1)*h+p)
    (hD : D = a + (p-1)*b - (p-1)*q - p)
    (hcover : q+1 ≤ m+u) (himage : u ≤ a)
    (hroots : (p-2)*m ≤ D+p-2) :
    2*q-h ≤ a+b ∧ (a+b = 2*q-h → u=a ∧ m=q+1-a ∧ D=(p-2)*(q-a)) := by
  have hs : 0 ≤ m+a-(q+1) := by omega
  have hs' := Int.mul_nonneg (show 0 ≤ p-2 by omega) hs
  have heq : (p-1)*(a+b-(2*q-h)) =
      (p-2)*(m+a-(q+1)) + (D+p-2 - (p-2)*m) := by grind
  constructor
  · apply Classical.byContradiction
    intro hh
    have hneg := Int.mul_neg_of_pos_of_neg (show 0 < p-1 by omega)
        (show a+b-(2*q-h) < 0 by omega)
    omega
  · intro ha
    have hz : (p-1)*(a+b-(2*q-h)) = 0 := by rw [ha, Int.sub_self, Int.mul_zero]
    have hc : m+a-(q+1) = 0 := by
      apply Classical.byContradiction
      intro hh
      have hp' := Int.mul_pos (show 0 < p-2 by omega) (show 0 < m+a-(q+1) by omega)
      omega
    refine ⟨by omega, by omega, ?_⟩
    grind
#print axioms excludeFour
#print axioms distance
end Gnomon.Pencil
