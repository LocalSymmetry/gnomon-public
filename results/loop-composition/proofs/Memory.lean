import Init
/-!
Algebra of the four-exit response. Only the additive structure of R
is used. The transfer maps are functions. They need not commute.
The claims describe the linear response table, not a specific circuit.
-/
namespace Composition.Memory
open Lean.Grind Std
variable {R : Type} [CommRing R]

def Plus (f : R → R) : Prop := ∀ x y, f (x+y) = f x + f y

def two (a : R → R) (u v : R) := v + a u
def three (b c : R → R) (u v w : R) := w + b u + c v
def lag31 (a b c : R → R) (x : R) := b x - c (a x)
def lag42 (c e f : R → R) (x : R) := e x - f (c x)
def lag41 (a b c d e f : R → R) (x : R) :=
  d x - f (b x) - e (a x) + f (c (a x))

-- Inputs u,v,w,z are normalized pulses. Transfer maps in order
-- a,b,c,d,e,f are T21,T31,T32,T41,T42,T43.
theorem third (a b c : R → R) (hc : Plus c) (u v w : R) :
    w + c (two a u v) + lag31 a b c u = three b c u v w := by
  simp [two, three, lag31, Plus] at *
  rw [hc]
  grind

def remember (a b c d e f : R → R) (x y : R) :=
  lag41 a b c d e f x + lag42 c e f y

theorem fourth (a b c d e f : R → R) (hc : Plus c)
    (he : Plus e) (hf : Plus f) (u v w z : R) :
    z + f (three b c u v w) + remember a b c d e f u (two a u v) =
    z + d u + e v + f w := by
  unfold Plus at *
  simp only [remember, lag41, lag42, two, three, hc, he, hf]
  grind

theorem zeroOfPlus (a : R → R) (ha : Plus a) : a 0 = 0 := by
  have h := ha 0 0
  have hz : (0:R) + 0 = 0 := by grind
  rw [hz] at h
  grind

theorem resetFourth (a b c d e f : R → R) (hc : Plus c)
    (he : Plus e) (hf : Plus f) (u v w : R)
    (secondHeld : two a u v = 0) (thirdHeld : three b c u v w = 0) :
    d u + e v + f w = lag41 a b c d e f u := by
  have h := fourth a b c d e f hc he hf u v w 0
  rw [secondHeld, thirdHeld] at h
  simp only [remember, lag42, zeroOfPlus c hc, zeroOfPlus e he,
    zeroOfPlus f hf] at h
  grind

#print axioms third
#print axioms fourth
#print axioms resetFourth
end Composition.Memory
