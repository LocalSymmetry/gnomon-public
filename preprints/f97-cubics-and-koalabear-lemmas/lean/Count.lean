import Std

/-!
Finite incidence argument for four words.  Each mask is true exactly where
that word matches the centre in the whole symbol.  A list enumerates the
coordinates.  No field hypotheses enter these counts.  In a polynomial
application the caller supplies the pair bounds from the root bound.
-/

namespace Gnomon

variable {α : Type}

def tally : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + tally xs f

def hits (xs : List α) (a : α → Bool) :=
  tally xs fun x => (a x).toNat

def pair (xs : List α) (a b : α → Bool) :=
  tally xs fun x => (a x && b x).toNat

def common (xs : List α) (a b c : α → Bool) :=
  tally xs fun x => (a x && b x && c x).toNat

/-- Coordinates of the third mask inside the union of the first two. -/
def attached (xs : List α) (a b c : α → Bool) :=
  tally xs fun x => ((a x || b x) && c x).toNat

def missed (xs : List α) (a b c e : α → Bool) :=
  tally xs fun x => (!(a x || b x || c x || e x)).toNat

def piece (a b c : Bool) :=
  (a && b).toNat + (a && c).toNat + (b && c).toNat - (a && b && c).toNat

def W (xs : List α) (a b c : α → Bool) :=
  tally xs fun x => piece (a x) (b x) (c x)

theorem triple_row (a b c : Bool) :
    piece a b c + (a && b && c).toNat =
      (a && b).toNat + (a && c).toNat + (b && c).toNat ∧
    piece a b c = (a && b).toNat + ((a || b) && c).toNat ∧
    piece a b c = (a && c).toNat + ((a || c) && b).toNat ∧
    piece a b c = (b && c).toNat + ((b || c) && a).toNat ∧
    a.toNat + b.toNat + c.toNat ≤ piece a b c + 1 := by
  cases a <;> cases b <;> cases c <;> decide

/-- The first identity avoids any ambiguity about truncated subtraction. -/
theorem triple_count (xs : List α) (a b c : α → Bool) :
    W xs a b c + common xs a b c = pair xs a b + pair xs a c + pair xs b c ∧
    W xs a b c = pair xs a b + attached xs a b c ∧
    W xs a b c = pair xs a c + attached xs a c b ∧
    W xs a b c = pair xs b c + attached xs b c a ∧
    hits xs a + hits xs b + hits xs c ≤ W xs a b c + xs.length := by
  induction xs with
  | nil => simp [W, hits, pair, common, attached, tally]
  | cons x xs ih =>
    have h := triple_row (a x) (b x) (c x)
    simp only [W, hits, pair, common, attached, tally, List.length_cons] at ih ⊢
    omega

def rowTotal (a b c e : Bool) :=
  piece a b c + piece a b e + piece a c e + piece b c e

def table : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 5
  | _ => 8

theorem four_row (a b c e : Bool) :
    let k := a.toNat + b.toNat + c.toNat + e.toNat
    rowTotal a b c e = table k ∧
    2 * k ≤ rowTotal a b c e + 2 ∧
    3 * k ≤ rowTotal a b c e + 4 ∧
    k + (!(a || b || c || e)).toNat ≤ 1 +
      (a && b).toNat + (a && c).toNat + (a && e).toNat +
      (b && c).toNat + (b && e).toNat + (c && e).toNat := by
  cases a <;> cases b <;> cases c <;> cases e <;> decide

def total (xs : List α) (a b c e : α → Bool) :=
  W xs a b c + W xs a b e + W xs a c e + W xs b c e

theorem four_count (xs : List α) (a b c e : α → Bool) :
    let h := hits xs a + hits xs b + hits xs c + hits xs e
    2 * h ≤ total xs a b c e + 2 * xs.length ∧
    3 * h ≤ total xs a b c e + 4 * xs.length ∧
    h + missed xs a b c e ≤ xs.length +
      pair xs a b + pair xs a c + pair xs a e +
      pair xs b c + pair xs b e + pair xs c e := by
  induction xs with
  | nil => simp [total, W, hits, pair, missed, tally]
  | cons x xs ih =>
    have h := four_row (a x) (b x) (c x) (e x)
    simp only [rowTotal] at h
    simp only [total, W, hits, pair, missed, tally, List.length_cons] at ih ⊢
    omega

/-- At least two of four properties hold. -/
def two (P Q R S : Prop) : Prop :=
  (P ∧ Q) ∨ (P ∧ R) ∨ (P ∧ S) ∨ (Q ∧ R) ∨ (Q ∧ S) ∨ (R ∧ S)

theorem two_of_sum {u v w z cap s : Nat}
    (hu : u ≤ cap) (hv : v ≤ cap) (hw : w ≤ cap) (hz : z ≤ cap)
    (h : cap + 3 * s < u + v + w + z) :
    two (s < u) (s < v) (s < w) (s < z) := by
  unfold two
  omega

def three (P Q R S : Prop) : Prop :=
  (P ∧ Q ∧ R) ∨ (P ∧ Q ∧ S) ∨ (P ∧ R ∧ S) ∨ (Q ∧ R ∧ S)

theorem three_of_sum {u v w z cap s : Nat}
    (hu : u ≤ cap) (hv : v ≤ cap) (hw : w ≤ cap) (hz : z ≤ cap)
    (h : 2 * cap + 2 * s < u + v + w + z) :
    three (s < u) (s < v) (s < w) (s < z) := by
  unfold three
  omega

structure Quartet (xs : List α) (a b c e : α → Bool) (t d : Nat) : Prop where
  ha : t ≤ hits xs a
  hb : t ≤ hits xs b
  hc : t ≤ hits xs c
  he : t ≤ hits xs e
  ab : pair xs a b ≤ d
  ac : pair xs a c ≤ d
  ae : pair xs a e ≤ d
  bc : pair xs b c ≤ d
  be : pair xs b e ≤ d
  ce : pair xs c e ≤ d

variable {xs : List α} {a b c e : α → Bool} {t d : Nat}

theorem cap (hab : pair xs a b ≤ d) (hac : pair xs a c ≤ d)
    (hbc : pair xs b c ≤ d) : W xs a b c ≤ 3 * d := by
  have h := (triple_count xs a b c).1
  omega

theorem bounds (q : Quartet xs a b c e t d) :
    8 * t ≤ total xs a b c e + 2 * xs.length ∧
    12 * t ≤ total xs a b c e + 4 * xs.length ∧
    4 * t + missed xs a b c e ≤ xs.length + 6 * d := by
  have h := four_count xs a b c e
  cases q
  omega

/-- If the predicted total exceeds the one-exception ceiling, at least
two triples exceed s.  Either linear lower bound can give the result. -/
theorem criterion (q : Quartet xs a b c e t d) {s : Nat}
    (gap : 3 * d + 3 * s + 2 * xs.length < 8 * t ∨
           3 * d + 3 * s + 4 * xs.length < 12 * t) :
    two (s < W xs a b c) (s < W xs a b e)
        (s < W xs a c e) (s < W xs b c e) := by
  apply two_of_sum (cap q.ab q.ac q.bc) (cap q.ab q.ae q.be)
    (cap q.ac q.ae q.ce) (cap q.bc q.be q.ce)
  have h := bounds q
  unfold total at h
  omega

/-- Combinatorial input to the projection proof.  A saturated pair
and more than d distinct positions of the third word in their union
when the coordinate list has no repeats. -/
def witness (xs : List α) (a b c : α → Bool) (d : Nat) : Prop :=
  (pair xs a b = d ∧ d < attached xs a b c) ∨
  (pair xs a c = d ∧ d < attached xs a c b) ∨
  (pair xs b c = d ∧ d < attached xs b c a)

theorem saturated (hab : pair xs a b ≤ d) (hac : pair xs a c ≤ d)
    (hbc : pair xs b c ≤ d) (h : max (2 * d) (3 * (d - 1)) < W xs a b c) :
    witness xs a b c d := by
  have h' := triple_count xs a b c
  unfold witness
  omega

theorem projection (q : Quartet xs a b c e t d)
    (h : two (max (2 * d) (3 * (d - 1)) < W xs a b c)
             (max (2 * d) (3 * (d - 1)) < W xs a b e)
             (max (2 * d) (3 * (d - 1)) < W xs a c e)
             (max (2 * d) (3 * (d - 1)) < W xs b c e)) :
    two (witness xs a b c d) (witness xs a b e d)
        (witness xs a c e d) (witness xs b c e d) := by
  have f := saturated q.ab q.ac q.bc
  have g := saturated q.ab q.ae q.be
  have i := saturated q.ac q.ae q.ce
  have j := saturated q.bc q.be q.ce
  unfold two at *
  rcases h with h | h | h | h | h | h
  · exact .inl ⟨f h.1, g h.2⟩
  · exact .inr (.inl ⟨f h.1, i h.2⟩)
  · exact .inr (.inr (.inl ⟨f h.1, j h.2⟩))
  · exact .inr (.inr (.inr (.inl ⟨g h.1, i h.2⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨g h.1, j h.2⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨i h.1, j h.2⟩))))

theorem cubic (n : xs.length = 32) (q : Quartet xs a b c e 12 3) :
    32 ≤ total xs a b c e ∧
    missed xs a b c e ≤ 2 ∧
    two (6 < W xs a b c) (6 < W xs a b e)
        (6 < W xs a c e) (6 < W xs b c e) ∧
    three (6 < W xs a b c) (6 < W xs a b e)
          (6 < W xs a c e) (6 < W xs b c e) ∧
    two (7 < W xs a b c) (7 < W xs a b e)
        (7 < W xs a c e) (7 < W xs b c e) ∧
    two (witness xs a b c 3) (witness xs a b e 3)
        (witness xs a c e 3) (witness xs b c e 3) := by
  have h := bounds q
  have h6 := criterion q (s := 6) (by omega)
  have h7 := criterion q (s := 7) (by omega)
  refine ⟨by omega, by omega, h6, ?_, h7, projection q h6⟩
  apply three_of_sum (cap q.ab q.ac q.bc) (cap q.ab q.ae q.be)
    (cap q.ac q.ae q.ce) (cap q.bc q.be q.ce)
  unfold total at h
  omega

end Gnomon
