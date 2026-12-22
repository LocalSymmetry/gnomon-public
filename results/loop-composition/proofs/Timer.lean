import Init
/-!
Sharp transition obstruction for a stationary two-state controller. The
numerical overlap of the relevant closed score intervals is checked in
code/timer_bounds.py. Each theorem here concerns their common observation.
-/
namespace Composition.Timer

-- Fix the common input y. emit and step are the two Boolean functions
-- obtained by fixing that input, with the old bit left free.
theorem repetition (emit step : Bool → Bool) (s t : Bool)
    (hs : emit s = false) (hss : emit (step s) = false)
    (ht : emit t = false) (htt : emit (step t) = true) : False := by
  have neq : s ≠ t := by
    intro h
    rw [h] at hss
    exact Bool.noConfusion (hss.symm.trans htt)
  have used : step t = s ∨ step t = t := by
    cases h : step t <;> cases s <;> cases t <;> simp_all
  rcases used with h | h
  · rw [h, hs] at htt
    contradiction
  · rw [h, ht] at htt
    contradiction

-- More general overlap witness. Input y can occur at the start,
-- after one z, and after two z values. The first two histories
-- need zero at y and the third needs one. step is the transition
-- at z while emit is the output function at y.
theorem twoSymbols (emit step : Bool → Bool) (q : Bool)
    (h0 : emit q = false) (h1 : emit (step q) = false)
    (h2 : emit (step (step q)) = true) : False :=
  repetition emit step q (step q) h0 h1 h1 h2

-- With a state-only output, two wait states must be the same as
-- soon as any other state can emit true.
theorem stateOnly (emit step : Bool → Bool) (s t : Bool)
    (hs : emit s = false) (hss : emit (step s) = false)
    (ht : emit t = false) (htt : emit (step t) = true) : False :=
  repetition emit step s t hs hss ht htt

def pending (s b : Bool) := !s && b
theorem waitThenFire (a b : Bool) :
    let u := pending false false
    let v := pending u true
    let w := pending v a
    [false, u, v, w] = [false, false, true, false] ∧
    pending w b = b := by
  cases a <;> cases b <;> decide

theorem alternate (b d : Bool) :
    let output := fun (s x : Bool) => s && x
    let q₁ := true
    let q₂ := !q₁
    let q₃ := !q₂
    let q₄ := !q₃
    [output q₁ false, output q₂ b, output q₃ true, output q₄ d] =
      [false, false, true, false] := by
  cases b <;> cases d <;> decide

#print axioms repetition
#print axioms twoSymbols
#print axioms stateOnly
#print axioms waitThenFire
#print axioms alternate
end Composition.Timer
