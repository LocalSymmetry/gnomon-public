import Std
namespace Boundary

variable {X Y : Type}

/-- A row of the transfer matrix applied to a signed array. -/
def dot (xs : List X) (a f : X → Int) : Int :=
  (xs.map (fun x => a x * f x)).sum

theorem dot_sub (xs : List X) (a f g : X → Int) :
    dot xs a (fun x => f x - g x) = dot xs a f - dot xs a g := by
  unfold dot
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [Int.mul_sub]
    omega

/-- Use integer weights with a common denominator for the two orbit measures.
    A column on one mode is indexed by the fixed coordinates to its left and right. -/
def line (f : List X → Int) (l r : List X) (x : X) : Int :=
  f (l ++ x :: r)

def nullspace (xs : List X) (D : Y → X → Int) (v : X → Int) : Prop :=
  ∀ y, dot xs (D y) v = 0

def allLines (n : Nat) (W : (X → Int) → Prop) (f : List X → Int) : Prop :=
  ∀ l r : List X, l.length + 1 + r.length = n → W (line f l r)

theorem measured_iff (n : Nat) (xs : List X) (D : Y → X → Int)
    (p q : List X → Int) :
    (∀ l r : List X, l.length + 1 + r.length = n →
       ∀ y, dot xs (D y) (line p l r) = dot xs (D y) (line q l r)) ↔
    allLines n (nullspace xs D) (fun w => p w - q w) := by
  unfold allLines nullspace line
  have subzero (u v : Int) : u - v = 0 ↔ u = v := by omega
  simp only [dot_sub, subzero]

theorem tail_lines {W : (X → Int) → Prop} {n : Nat} {f : List X → Int}
    (h : allLines (n+1) W f) (x : X) :
    allLines n W (fun r => f (x::r)) := by
  intro l r hr
  exact h (x::l) r (by simp only [List.length_cons]; omega)

theorem injective_case {W : (X → Int) → Prop} {n : Nat} {f : List X → Int}
    (zero : ∀ v, W v → ∀ x, v x = 0) (h : allLines (n+1) W f)
    (x : X) (r : List X) (len : r.length = n) : f (x::r) = 0 :=
  zero _ (h [] r (by simp [len, Nat.add_comm])) x

/-- A one-dimensional kernel with the generator normalized at base. -/
theorem factor {W : (X → Int) → Prop} {f : List X → Int}
    (b : X) (s : X → Int) (localLaw : ∀ v, W v → ∀ x, v x = s x * v b)
    (u : List X) (h : allLines u.length W f) :
    f u = (u.map s).prod * f (List.replicate u.length b) := by
  induction u generalizing f with
  | nil => simp
  | cons x u ih =>
    have e := localLaw _ (h [] u (by simp [Nat.add_comm])) x
    change f (x::u) = s x * f (b::u) at e
    have a := ih (f := fun r => f (b::r)) (tail_lines h b)
    rw [e,a]
    simp [List.replicate_succ, Int.mul_assoc]

/-- Exact converse. -/
theorem product_lines {W : (X → Int) → Prop} (n : Nat)
    (s : X → Int) (c : Int) (closed : ∀ k : Int, W (fun x => s x * k)) :
    allLines n W (fun u => (u.map s).prod * c) := by
  intro l r _
  have e : line (fun u => (u.map s).prod * c) l r =
      fun x => s x * ((l.map s).prod * (r.map s).prod * c) := by
    funext x
    simp only [line, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
    ac_rfl
  rw [e]
  exact closed _

/-- If every nonzero line has at least m active places, there is an
    injection from m-ary words of length n into the joint support.
    Recursive tuples avoid any assumptions about order on X. -/
def Words (m : Nat) : Nat → Type
  | 0 => Unit
  | n+1 => Fin m × Words m n

def Rich (m : Nat) (W : (X → Int) → Prop) : Prop :=
  ∀ v, W v → (∃ x, v x ≠ 0) →
    ∃ p : Fin m → X, (∀ i j, p i = p j → i = j) ∧ ∀ i, v (p i) ≠ 0

theorem support_product {W : (X → Int) → Prop} {m : Nat} (localSize : Rich m W)
    (n : Nat) (f : List X → Int) (h : allLines n W f)
    (active : ∃ u, List.length u = n ∧ f u ≠ 0) :
    ∃ g : Words m n → List X, (∀ i j, g i = g j → i = j) ∧
      ∀ i, (g i).length = n ∧ f (g i) ≠ 0 := by
  induction n generalizing f with
  | zero =>
    obtain ⟨w, hw, hn⟩ := active
    refine ⟨fun _ => w, ?_, fun _ => ⟨hw,hn⟩⟩
    intro i j _
    change Unit at i j
    cases i; cases j; rfl
  | succ n ih =>
    obtain ⟨w, hw, hn⟩ := active
    cases w with
    | nil => simp at hw
    | cons x r =>
      simp only [List.length_cons] at hw
      obtain ⟨p, pinj, pn⟩ := localSize _ (h [] r (by simp only [List.length_nil]; omega)) ⟨x,hn⟩
      have step (i : Fin m) := ih (fun u => f (p i :: u)) (tail_lines h (p i))
        ⟨r, by omega, pn i⟩
      let q := fun i => Classical.choose (step i)
      have spec := fun i => Classical.choose_spec (step i)
      change ∃ g : Fin m × Words m n → List X, _
      refine ⟨fun i => p i.1 :: q i.1 i.2, ?_, ?_⟩
      · rintro ⟨i,a⟩ ⟨j,b⟩ he
        change p i :: q i a = p j :: q j b at he
        have eq := List.cons.inj he
        have hij := pinj _ _ eq.1
        subst j
        have hab : a = b := (spec i).1 _ _ eq.2
        subst b
        rfl
      · rintro ⟨i,a⟩
        have ha := (spec i).2 a
        exact ⟨congrArg Nat.succ ha.1, ha.2⟩

#print axioms measured_iff
#print axioms injective_case
#print axioms factor
#print axioms product_lines
#print axioms support_product
end Boundary
