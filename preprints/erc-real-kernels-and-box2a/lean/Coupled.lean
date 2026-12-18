import Std

namespace Coupled
/- A common zero persists up the commutator ladder.
   Evaluation is on a single signed input, in a coordinate space. -/
theorem ladder {X Y : Type} (D : X → X) (zero : X)
    (B : Nat → X → Y → Int) (L : (Y → Int) → Y → Int)
    (Lzero : L (fun _ => 0) = fun _ => 0)
    (Bzero : ∀ j, B j zero = fun _ => 0)
    (comm : ∀ j x y, B j (D x) y - L (B j x) y = ((j : Int)+1) * B (j+1) x y)
    (x : X) (hd : D x = zero) (hr : B 0 x = fun _ => 0) :
    ∀ j, B j x = fun _ => 0 := by
  intro j
  induction j with
  | zero => exact hr
  | succ j ih =>
    funext y
    have h := comm j x y
    rw [hd, Bzero, ih, Lzero] at h
    have m : ((j : Int)+1) * B (j+1) x y = 0 := by omega
    exact (Int.mul_eq_zero.mp m).resolve_left (by omega)

/- Exact uniqueness for the binary bag equations. The variables are signed
   differences after clearing denominators. At the left edge there is no
   incoming release from a column with negative inactive count. -/
theorem binaryBag (a : Nat) (pos : 0 < a) (f : Nat → Nat → Int)
    (left : (a : Int) * f 0 0 = 0)
    (release : ∀ j, (a : Int) * f 0 (j+1) + f 1 j = 0)
    (damage : ∀ i j, i < a →
      ((a : Int) - i) * f i j + ((i : Int)+1) * f (i+1) j = 0) :
    ∀ j i, i ≤ a → f i j = 0 := by
  have column (j : Nat) (h : f 0 j = 0) : ∀ i, i ≤ a → f i j = 0 := by
    intro i
    induction i with
    | zero => exact fun _ => h
    | succ i ih =>
      intro lt
      have m := damage i j (by omega)
      rw [ih (by omega), Int.mul_zero, Int.zero_add] at m
      exact (Int.mul_eq_zero.mp m).resolve_left (by omega)
  intro j
  induction j with
  | zero => exact column 0 ((Int.mul_eq_zero.mp left).resolve_left (by omega))
  | succ j ih =>
    apply column
    have m := release j
    rw [ih 1 (by omega), Int.add_zero] at m
    exact (Int.mul_eq_zero.mp m).resolve_left (by omega)

#print axioms ladder
#print axioms binaryBag
end Coupled
