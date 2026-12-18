import Std

/-!
Two algebra-free steps of scalar error correction.

* A table with a good row and a good column has its maximum row minimum
  in the target interval. The table entries may be asymmetric.
* Two exact explanations of one received vector coincide whenever deletion
  of at most twice the error budget preserves injectivity.

The existence and accuracy of the restricted predictors, and injectivity
of the surviving observations, are hypotheses. No particular measurement
matrix, noise model, duality theorem or neural realization is assumed proved.
-/

set_option autoImplicit false

namespace IWSP

universe u v w z

/-- A finite nonempty list. Its first entry seeds the fold, so the value
type needs no default element, bottom or top. Repetitions are allowed. -/
structure Family (I : Type u) where
  first : I
  rest : List I

namespace Family

variable {I : Type u} {V : Type v}

def items (d : Family I) : List I := d.first :: d.rest

def fold (d : Family I) (op : V → V → V) (f : I → V) : V :=
  d.rest.foldr (fun i acc => op (f i) acc) (f d.first)

/-- A predicate distributing over the binary operation as conjunction
holds for the fold exactly when it holds at every input. -/
private theorem fold_iff (d : Family I) (op : V → V → V) (f : I → V)
    (P : V → Prop) (step : ∀ a b, P (op a b) ↔ P a ∧ P b) :
    P (d.fold op f) ↔ ∀ i ∈ d.items, P (f i) := by
  have aux (xs : List I) :
      P (xs.foldr (fun i acc => op (f i) acc) (f d.first)) ↔
        P (f d.first) ∧ ∀ i ∈ xs, P (f i) := by
    induction xs with
    | nil =>
        exact ⟨fun h => ⟨h, List.forall_mem_nil _⟩, fun h => h.1⟩
    | cons i xs ih =>
        have join := step (f i) (xs.foldr (fun j acc => op (f j) acc) (f d.first))
        constructor
        · intro h
          obtain ⟨hi, ht⟩ := join.mp h
          obtain ⟨h₀, hs⟩ := ih.mp ht
          exact ⟨h₀, List.forall_mem_cons.mpr ⟨hi, hs⟩⟩
        · intro h
          obtain ⟨hi, hs⟩ := List.forall_mem_cons.mp h.2
          exact join.mpr ⟨hi, ih.mpr ⟨h.1, hs⟩⟩
  exact (aux d.rest).trans (List.forall_mem_cons (p := fun i => P (f i))
    (a := d.first) (l := d.rest)).symm

variable [LE V] [Min V] [Max V]

def maxMin (d : Family I) (f : I → I → V) : V :=
  d.fold max (fun s => d.fold min (f s))

omit [Max V] in
theorem le_fold_min_iff [Std.LawfulOrderInf V] (d : Family I) (f : I → V) (a : V) :
    a ≤ d.fold min f ↔ ∀ i ∈ d.items, a ≤ f i :=
  d.fold_iff min f (fun x => a ≤ x) (fun _ _ => Std.le_min_iff)

omit [Min V] in
theorem fold_max_le_iff [Std.LawfulOrderSup V] (d : Family I) (f : I → V) (b : V) :
    d.fold max f ≤ b ↔ ∀ i ∈ d.items, f i ≤ b :=
  d.fold_iff max f (fun x => x ≤ b) (fun _ _ => Std.max_le_iff)

variable [Std.IsPreorder V] [Std.LawfulOrderInf V] [Std.LawfulOrderSup V]

/-- The decoder does not take the true support as input. It is used only
as a witness in this proof. -/
theorem maxMin_bounds (d : Family I) (f : I → I → V) (lo hi : V)
    (witness : ∃ H ∈ d.items, (∀ t ∈ d.items, lo ≤ f H t) ∧
                              (∀ s ∈ d.items, f s H ≤ hi)) :
    lo ≤ d.maxMin f ∧ d.maxMin f ≤ hi := by
  obtain ⟨H, hH, goodRow, goodCol⟩ := witness
  let row (s : I) := d.fold min (f s)
  have lb : lo ≤ row H := (d.le_fold_min_iff (f H) lo).mpr goodRow
  have each : ∀ s ∈ d.items, row s ≤ d.fold max row :=
    (d.fold_max_le_iff row _).mp (Std.IsPreorder.le_refl _)
  refine ⟨Std.IsPreorder.le_trans _ _ _ lb (each H hH), (d.fold_max_le_iff row hi).mpr ?_⟩
  intro s hs
  have atH := (d.le_fold_min_iff (f s) (row s)).mp (Std.IsPreorder.le_refl _) H hH
  exact Std.IsPreorder.le_trans _ _ _ atH (goodCol s hs)

end Family

section Predictions

variable {Row : Type u} {Reading : Type v} {V : Type w}

/-- A predictor receives values only on the complement of both supports. -/
abbrev Survivors (S T : Row → Prop) := {i : Row // ¬ S i ∧ ¬ T i}

abbrev Predictor (Row : Type u) (Reading : Type v) (V : Type w) :=
  (S T : Row → Prop) → (Survivors S T → Reading) → V

variable [LE V] [Min V] [Max V]

def decode (d : Family (Row → Prop)) (predict : Predictor Row Reading V)
    (y : Row → Reading) : V :=
  d.maxMin (fun S T => predict S T (fun i => y i.val))

variable [Std.IsPreorder V] [Std.LawfulOrderInf V] [Std.LawfulOrderSup V]

/-- For a fixed underlying signal, `good i r` can mean that reading `r` is
within the coordinatewise noise tolerance at row `i`. A listed support may
cover more bad positions than actually occurred. -/
theorem decode_bounds (d : Family (Row → Prop)) (predict : Predictor Row Reading V)
    (y : Row → Reading) (good : Row → Reading → Prop) (lo hi : V)
    (accurate : ∀ S ∈ d.items, ∀ T ∈ d.items, ∀ z : Survivors S T → Reading,
      (∀ i, good i.val (z i)) → lo ≤ predict S T z ∧ predict S T z ≤ hi)
    (covered : ∃ H ∈ d.items, ∀ i, ¬ H i → good i (y i)) :
    lo ≤ decode d predict y ∧ decode d predict y ≤ hi := by
  obtain ⟨H, hH, clean⟩ := covered
  unfold decode
  apply Family.maxMin_bounds
  refine ⟨H, hH, ?_, ?_⟩
  · intro T hT
    exact (accurate H hH T hT (fun i => y i.val)
      (fun i => clean i.val i.property.1)).1
  · intro S hS
    exact (accurate S hS H hH (fun i => y i.val)
      (fun i => clean i.val i.property.2)).2

end Predictions

section Uniqueness

variable {Row : Type u} {Reading : Type v} {Signal : Type w}

/-- A covering list of length at most `k` witnesses a support bound.
No decidable equality or finite enumeration of all rows is needed. -/
def AtMost (k : Nat) (S : Row → Prop) : Prop :=
  ∃ xs : List Row, xs.length ≤ k ∧ ∀ i, S i → i ∈ xs

-- Direct induction avoids the propositional extensionality dependency
-- of the standard library's general append length lemma in Lean 4.36.
private theorem append_length (xs ys : List Row) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons _ _ ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem AtMost.union {k l : Nat} {S T : Row → Prop} (s : AtMost k S) (t : AtMost l T) :
    AtMost (k + l) (fun i => S i ∨ T i) := by
  obtain ⟨xs, hx, hs⟩ := s
  obtain ⟨ys, hy, ht⟩ := t
  refine ⟨xs ++ ys, ?_, ?_⟩
  · exact (append_length xs ys).symm ▸ Nat.add_le_add hx hy
  · intro i h
    exact h.elim (fun hi => List.mem_append_left ys (hs i hi))
                 (fun hi => List.mem_append_right xs (ht i hi))

def DeletionInjective (k : Nat) (A : Signal → Row → Reading) : Prop :=
  ∀ U : Row → Prop, AtMost k U → ∀ x x',
    (∀ i, ¬ U i → A x i = A x' i) → x = x'

/-- The received vector agrees exactly with the stated signal off some
support of size at most `k`. -/
def Fits (k : Nat) (A : Signal → Row → Reading) (y : Row → Reading) (x : Signal) : Prop :=
  ∃ S : Row → Prop, AtMost k S ∧ ∀ i, ¬ S i → y i = A x i

theorem unique_of_deletion {k l : Nat} {A : Signal → Row → Reading}
    (inj : DeletionInjective (k + l) A) {y : Row → Reading} {x x' : Signal}
    (hx : Fits k A y x) (hx' : Fits l A y x') : x = x' := by
  obtain ⟨S, hS, onS⟩ := hx
  obtain ⟨T, hT, onT⟩ := hx'
  apply inj (fun i => S i ∨ T i) (hS.union hT) x x'
  intro i outside
  exact (onS i (fun h => outside (.inl h))).symm.trans
    (onT i (fun h => outside (.inr h)))

theorem two_error_unique {A : Signal → Row → Reading}
    (inj : DeletionInjective 4 A) {y : Row → Reading} {x x' : Signal}
    (hx : Fits 2 A y x) (hx' : Fits 2 A y x') : x = x' :=
  unique_of_deletion (k := 2) (l := 2) inj hx hx'

end Uniqueness

section ExactDecoding

variable {Row : Type u} {Reading : Type v} {Signal : Type w} {V : Type z}
variable [LE V] [Min V] [Max V] [Std.IsPartialOrder V]
         [Std.LawfulOrderInf V] [Std.LawfulOrderSup V]

/-- A single fixed table of predictors recovers a scalar task for every
received vector with at most `k` exact corruptions. The support list only
needs to cover each possible error set by a listed superset. -/
theorem decode_exact_of_fits {k : Nat} (A : Signal → Row → Reading) (task : Signal → V)
    (d : Family (Row → Prop)) (predict : Predictor Row Reading V)
    (covers : ∀ H, AtMost k H → ∃ S ∈ d.items, ∀ i, H i → S i)
    (predicts : ∀ S ∈ d.items, ∀ T ∈ d.items, ∀ x : Signal, ∀ r : Survivors S T → Reading,
      (∀ i, r i = A x i.val) → predict S T r = task x)
    {x : Signal} {y : Row → Reading} (fit : Fits k A y x) :
    decode d predict y = task x := by
  obtain ⟨H, hH, clean⟩ := fit
  obtain ⟨S, hS, sub⟩ := covers H hH
  have bounds := decode_bounds d predict y (fun i value => value = A x i) (task x) (task x)
    (fun s hs t ht r agree => by
      rw [predicts s hs t ht x r agree]
      exact ⟨Std.IsPreorder.le_refl _, Std.IsPreorder.le_refl _⟩)
    ⟨S, hS, fun i hi => clean i (fun h => hi (sub i h))⟩
  exact Std.IsPartialOrder.le_antisymm _ _ bounds.2 bounds.1

end ExactDecoding
end IWSP

#print axioms IWSP.Family.le_fold_min_iff
#print axioms IWSP.Family.fold_max_le_iff
#print axioms IWSP.Family.maxMin_bounds
#print axioms IWSP.decode_bounds
#print axioms IWSP.AtMost.union
#print axioms IWSP.unique_of_deletion
#print axioms IWSP.two_error_unique
#print axioms IWSP.decode_exact_of_fits

set_option autoImplicit false
namespace IWSP

universe u v w
variable {Row : Type u} {Reading : Type v} {Signal : Type w}

/-- Split any small witness list into two error supports. -/
private theorem parts (k l : Nat) (xs : List Row) (h : xs.length ≤ k+l) :
    ∃ us vs : List Row, us.length ≤ k ∧ vs.length ≤ l ∧
      ∀ i ∈ xs, i ∈ us ∨ i ∈ vs := by
  induction k generalizing xs with
  | zero =>
    refine ⟨[],xs,Nat.le_refl _,?_,fun i hi => Or.inr hi⟩
    exact Nat.zero_add l ▸ h
  | succ k ih =>
    cases xs with
    | nil => exact ⟨[],[], Nat.zero_le _,Nat.zero_le _, fun _ hi => nomatch hi⟩
    | cons a xs =>
      have h' : xs.length ≤ k+l := Nat.le_of_succ_le_succ (Nat.succ_add k l ▸ h)
      obtain ⟨us,vs,hu,hv,hboth⟩ := ih xs h'
      refine ⟨a::us,vs,Nat.succ_le_succ hu,hv,?_⟩
      intro i hi
      cases hi with
      | head => exact Or.inl (.head _)
      | tail _ hin =>
        exact (hboth i hin).elim (fun m => Or.inl (.tail _ m)) Or.inr

private theorem choose_left {P : Prop} [d : Decidable P] {a b : Reading} (yes : P) :
    (if P then a else b) = a := by
  cases d with
  | isTrue => rfl
  | isFalse h => exact (h yes).elim

private theorem choose_right {P : Prop} [d : Decidable P] {a b : Reading} (no : ¬P) :
    (if P then a else b) = b := by
  cases d with
  | isTrue h => exact (no h).elim
  | isFalse => rfl

variable [DecidableEq Row]

private def directMem (i : Row) : (xs : List Row) → Decidable (i ∈ xs)
  | [] => .isFalse (fun h => nomatch h)
  | x::xs =>
    match decEq i x with
    | .isTrue e => .isTrue (e.symm ▸ List.Mem.head xs)
    | .isFalse ne =>
      match directMem i xs with
      | .isTrue h => .isTrue (.tail x h)
      | .isFalse nh => .isFalse (fun m => by
          cases m with
          | head => exact ne rfl
          | tail _ h => exact nh h)

theorem make_common_reading {k l : Nat} (A : Signal → Row → Reading)
    (x x' : Signal) (U : Row → Prop) (small : AtMost (k+l) U)
    (agree : ∀ i, ¬ U i → A x i = A x' i) :
    ∃ y, Fits k A y x ∧ Fits l A y x' := by
  obtain ⟨xs,h,hs⟩ := small
  obtain ⟨us,vs,hu,hv,cover⟩ := parts k l xs h
  letI : ∀ (i : Row), Decidable (i ∈ us) := fun i => directMem i us
  let y (i : Row) := if i ∈ us then A x' i else A x i
  refine ⟨y, ⟨fun i => i ∈ us, ⟨us,hu,fun _ hi => hi⟩,?_⟩,
             ⟨fun i => i ∈ vs, ⟨vs,hv,fun _ hi => hi⟩,?_⟩⟩
  · intro i hi
    exact choose_right hi
  · intro i hi
    cases directMem i us with
    | isTrue hmem => exact choose_left hmem
    | isFalse hmem =>
      have hout : ¬ U i := fun hh => (cover i (hs i hh)).elim hmem hi
      exact (choose_right hmem).trans (agree i hout)

theorem deletion_iff_unique (k l : Nat) (A : Signal → Row → Reading) :
    DeletionInjective (k+l) A ↔
      ∀ y x x', Fits k A y x → Fits l A y x' → x = x' := by
  constructor
  · exact fun inj _ _ _ fx fy => unique_of_deletion inj fx fy
  · intro unique U small x x' h
    obtain ⟨y,hx,hx'⟩ := make_common_reading (k:=k) (l:=l) A x x' U small h
    exact unique y x x' hx hx'

theorem four_iff_two (A : Signal → Row → Reading) :
    DeletionInjective 4 A ↔
      ∀ y x x', Fits 2 A y x → Fits 2 A y x' → x = x' :=
  deletion_iff_unique 2 2 A

end IWSP
#print axioms IWSP.make_common_reading
#print axioms IWSP.deletion_iff_unique
#print axioms IWSP.four_iff_two
