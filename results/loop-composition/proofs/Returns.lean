import Init
/-!
Algebra for the composition measurements. The four-step recurrence uses
one pulse coordinate at each use. The vector version in the note retains
the order of multiplication. The last theorem proves cancellation for any
function affine in each of three gates, with paired schedules centered
at (x,y,z). There is no appeal to neural network or logarithm axioms.
-/
namespace Composition
open Lean.Grind Std
variable {R : Type} [CommRing R]

def fourth (a b c d i j k l m n t : R) : R :=
  let p := t*a
  let q := t*(b+i*p)
  let r := t*(c+j*p+k*q)
  t*(d+l*p+m*q+n*r)

-- i,j,k,l,m,n are K21,K31,K32,K41,K42,K43 respectively.
theorem threeReturns (a b c d i j k l m n t : R) :
    fourth a b c d i j k l m n t =
      t*d+t^2*(l*a+m*b+n*c)+t^3*(m*i*a+n*j*a+n*k*b)+t^4*(n*k*i*a) := by
  simp [fourth]
  grind

def fourReads (a b c d i j k l m n t x y z w : R) : R :=
  let p := t*(a+x)
  let q := t*(b+i*p+y)
  let r := t*(c+j*p+k*q+z)
  t*(d+l*p+m*q+n*r+w)

theorem fourDefects (a b c d i j k l m n t x y z w : R) :
    fourReads a b c d i j k l m n t x y z w - fourth a b c d i j k l m n t =
    fourth x y z w i j k l m n t := by
  simp [fourReads, fourth]
  grind

def view (a b : R) := (1-2*a)*(1-2*b)
def signed (a b c d : R) := a-b-c+d

theorem mixedSign :
    signed (1:R) 1 0 0 = 0 ∧ signed (1:R) 0 1 0 = 0 ∧
    signed (view (1:R) 1) (view 1 0) (view 0 1) (view 0 0) = 4 := by
  simp [view, signed]
  grind

def hidden (a b c d s : R) : R := d*(1-2*s*(a*b*c))
theorem everyFace (a b c d s t : R) (off : a*b*c*d=0) :
    hidden a b c d s = hidden a b c d t := by
  calc
    _ = d-2*s*(a*b*c*d) := by simp [hidden]; grind
    _ = d-2*t*(a*b*c*d) := by rw [off]; grind
    _ = _ := by simp [hidden]; grind

def polynomial (a b c d i j k l x y z : R) : R :=
  a+b*x+c*y+d*z+i*x*y+j*x*z+k*y*z+l*x*y*z

theorem pairDifference (a b c d i j k l x y z p q r u v w : R) :
    polynomial a b c d i j k l (x+p) (y+q) (z+r)
    + polynomial a b c d i j k l (x-p) (y-q) (z-r)
    - (polynomial a b c d i j k l (x+u) (y+v) (z+w)
    + polynomial a b c d i j k l (x-u) (y-v) (z-w)) =
    2*((i+l*z)*(p*q-u*v)+(j+l*y)*(p*r-u*w)+(k+l*x)*(q*r-v*w)) := by
  simp [polynomial]
  grind

theorem paired (a b c d i j k l x y z p q r u v w : R)
    (pq : p*q=u*v) (pr : p*r=u*w) (qr : q*r=v*w) :
    polynomial a b c d i j k l (x+p) (y+q) (z+r)
    + polynomial a b c d i j k l (x-p) (y-q) (z-r) =
    polynomial a b c d i j k l (x+u) (y+v) (z+w)
    + polynomial a b c d i j k l (x-u) (y-v) (z-w) := by
  have h := pairDifference a b c d i j k l x y z p q r u v w
  rw [pq, pr, qr] at h
  grind

#print axioms threeReturns
#print axioms fourDefects
#print axioms mixedSign
#print axioms everyFace
#print axioms pairDifference
#print axioms paired
end Composition
