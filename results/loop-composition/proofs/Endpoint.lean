import Init
/-!
Algebra behind the probability chord and exact signed loss composition.
No exponentials, derivatives or model runs are axiomatized here. Ring
identities check the cancellations after the analytic chain rules have
been applied. Integer charges model a common fixed-point scale.
-/
namespace Composition.Endpoint
open Lean.Grind Std
variable {R : Type} [CommRing R]

def bill (b m k : R) : R := b-k*m

theorem oneKey (a b c d u v w x k : R) :
    bill (b-a) (v-u) k + bill (c-b) (w-v) k + bill (d-c) (x-w) k =
      bill (d-a) (x-u) k := by
  simp [bill]
  grind

-- Any two comparisons sharing the endpoint recover the same signed total.
theorem average (p a b a' b' d : R) :
    (p*a+(1-p)*a') + (p*(b-a)+(1-p)*(b'-a')) +
    (p*(d-b)+(1-p)*(d-b')) = d := by
  grind

def mag (z : Int) : Int := if z < 0 then -z else z

theorem oneBit (a b c k : Int) (h : k ≤ a) (j : b ≤ -k) :
    mag (a+b+c) + 2*k ≤ mag a + mag b + mag c := by
  simp [mag]
  split <;> split <;> split <;> split <;> omega

theorem equalAtZero (a b c : Int) (z : a+b+c = 0)
    (h : mag a + mag b + mag c = mag (a+b+c)) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [z] at h
  simp [mag] at h
  split at h <;> split at h <;> split at h <;> omega

-- Write d=(1-t)*M1+t*M0. The physical full-endpoint weight is t*M0/d.
-- The right sides below are d times the mixed mass and A probability.
theorem mixedMass (t x y : R) :
    ((1-t)*y+t*x-t*x)*x+t*x*y = x*y := by
  grind

theorem mixedShare (t x y p q : R) :
    ((1-t)*y+t*x-t*x)*x*p+t*x*y*q = x*y*((1-t)*p+t*q) := by
  grind

-- q is conditional probability, g=B_m, h=B_mm. After clearing 4,
-- the left side is 4 H_qq q_m^2/H by the chain rule with H=1/M.
theorem curvature (q g h : R) :
    4*(h-q*(1-q))+(2*g-2*q+1)^2-2*(1-2*q)*(2*g-2*q+1)
      = 4*(h+g^2)-1 := by
  grind

-- The inverse of the weighted sigmoid slope is quadratic in y=exp(x).
-- c is the exponential of the shift on this presentation.
theorem twoPrices (y c r z : R) :
    (1-z)*y*(1+c*y)+z*c*y*(1+y)-r*(1+y)*(1+c*y) =
    (1-r)*c*y^2+(1-z+z*c-r*(1+c))*y-r := by
  grind

#print axioms oneKey
#print axioms average
#print axioms oneBit
#print axioms equalAtZero
#print axioms mixedMass
#print axioms mixedShare
#print axioms curvature
#print axioms twoPrices
end Composition.Endpoint
