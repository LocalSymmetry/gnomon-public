import Std

/-! Conditional residual triples and recognition by a single card.
No mathlib. The file treats an arbitrary alphabet of residual edges.
The passage from a graph deck to anchored pair multisets is in INDEX.md. -/

set_option autoImplicit false
namespace Gnomon

structure Triple (α : Type) where
  a : α
  b : α
  c : α

variable {α : Type}

def faces (t : Triple α) : List (α × α) :=
  [(t.a,t.b), (t.a,t.c), (t.b,t.c)]

def pairDeck (D : List (Triple α)) : List (α × α) := D.flatMap faces

def total {β : Type} (f : β → Int) : List β → Int
  | [] => 0
  | x :: xs => f x + total f xs

theorem sum_perm {β : Type} (f : β → Int) {l r : List β} (p : l.Perm r) :
    total f l = total f r := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [total, ih]
  | swap x y l => simp only [total]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def mass (h : α → Int) (t : Triple α) := h t.a + h t.b + h t.c
def square (v : Int) : Int := v*v
def score (h : α → Int) (p : α × α) :=
  2*square (h p.1 + h p.2) - square (h p.1) - square (h p.2)

theorem polarization (h : α → Int) (t : Triple α) :
    total (score h) (faces t) = 2*square (mass h t) := by
  simp only [total, score, faces, square, mass]
  grind

theorem contraction (h : α → Int) (D : List (Triple α)) :
    total (score h) (pairDeck D) = 2*total (fun t => square (mass h t)) D := by
  induction D with
  | nil => simp [total, pairDeck]
  | cons t ts ih =>
    have eq : total (score h) (pairDeck (t::ts)) =
        total (score h) (faces t) + total (score h) (pairDeck ts) := by
      simp [pairDeck, faces, total, Int.add_assoc]
    rw [eq, polarization, ih, total]
    omega

theorem sq_nonneg (v : Int) : 0 ≤ square v := by
  unfold square
  by_cases h : 0 ≤ v
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -v := by omega
    have he : (-v)*(-v) = v*v := by grind
    rw [← he]
    exact Int.mul_nonneg hn hn

theorem energy_nonneg (h : α → Int) (D : List (Triple α)) :
    0 ≤ total (fun t => square (mass h t)) D := by
  induction D with
  | nil => exact Int.le_refl _
  | cons t ts ih => exact Int.add_nonneg (sq_nonneg _) ih

theorem energy_zero (h : α → Int) (D : List (Triple α)) :
    total (fun t => square (mass h t)) D = 0 ↔ ∀ t ∈ D, mass h t = 0 := by
  induction D with
  | nil => simp [total]
  | cons t ts ih =>
    rw [total, List.forall_mem_cons, ← ih]
    have ha := sq_nonneg (mass h t)
    have hb := energy_nonneg h ts
    have hs : square (mass h t) = 0 ↔ mass h t = 0 := by
      simp [square, Int.mul_eq_zero]
    omega

theorem kernel_transfer (h : α → Int) {D E : List (Triple α)}
    (p : (pairDeck D).Perm (pairDeck E)) :
    (∀ t ∈ D, mass h t = 0) ↔ (∀ t ∈ E, mass h t = 0) := by
  have eq := sum_perm (score h) p
  rw [contraction, contraction] at eq
  rw [← energy_zero, ← energy_zero]
  omega

theorem edge_colour (h : α → Int) {D E : List (Triple α)}
    (p : (pairDeck D).Perm (pairDeck E))
    (legal : ∀ t ∈ D, mass h t = 0)
    {a b e f : α} (left : Triple.mk a b e ∈ D) (right : Triple.mk a b f ∈ E) :
    h e = h f := by
  have h₁ := legal _ left
  have h₂ := (kernel_transfer h p).mp legal _ right
  simp only [mass] at h₁ h₂
  omega

section Binary
variable {E : Type}

def penalty (x : Int) : Int := x*(x-1)
def binaryScore (h : E → Int) (p : E × E) : Int :=
  score h p - h p.1 - h p.2

theorem penalty_nn (x : Int) : 0 ≤ penalty x := by
  unfold penalty
  by_cases h : 1 ≤ x
  · exact Int.mul_nonneg (by omega) (by omega)
  · have he : (-x)*(1-x) = x*(x-1) := by grind
    rw [← he]
    exact Int.mul_nonneg (by omega) (by omega)

theorem contract_binary (h : E → Int) (D : List (Triple E)) :
    total (binaryScore h) (pairDeck D) =
      2 * total (fun t => penalty (mass h t)) D := by
  induction D with
  | nil => simp [total, pairDeck]
  | cons t ts ih =>
    have eq : total (binaryScore h) (pairDeck (t::ts)) =
        total (binaryScore h) (faces t) + total (binaryScore h) (pairDeck ts) := by
      simp [pairDeck, faces, total, Int.add_assoc]
    have localEq : total (binaryScore h) (faces t) = 2*penalty (mass h t) := by
      simp only [total, faces, binaryScore, score, square, mass, penalty]
      grind
    rw [eq, localEq, ih, total]
    omega

theorem binary_nn (h : E → Int) (D : List (Triple E)) :
    0 ≤ total (fun t => penalty (mass h t)) D := by
  induction D with
  | nil => exact Int.le_refl _
  | cons t ts ih => exact Int.add_nonneg (penalty_nn _) ih

theorem binary_zero (h : E → Int) (D : List (Triple E)) :
    total (fun t => penalty (mass h t)) D = 0 ↔
      ∀ t ∈ D, mass h t = 0 ∨ mass h t = 1 := by
  induction D with
  | nil => simp [total]
  | cons t ts ih =>
    rw [total, List.forall_mem_cons, ← ih]
    have ha := penalty_nn (mass h t)
    have hb := binary_nn h ts
    have hs : penalty (mass h t) = 0 ↔ mass h t = 0 ∨ mass h t = 1 := by
      unfold penalty
      rw [Int.mul_eq_zero]
      omega
    omega

theorem binary_transfer (h : E → Int) {D F : List (Triple E)}
    (p : (pairDeck D).Perm (pairDeck F)) :
    (∀ t ∈ D, mass h t = 0 ∨ mass h t = 1) ↔
    (∀ t ∈ F, mass h t = 0 ∨ mass h t = 1) := by
  have eq := sum_perm (binaryScore h) p
  rw [contract_binary, contract_binary] at eq
  rw [← binary_zero, ← binary_zero]
  omega

end Binary

section Line
-- An adjacency count falls by one on d of the m-1 other deletions.
def perEdge (m d : Int) := d * square (d-1) + (m-1-d) * square d

theorem line_contribution (m d : Int) :
    perEdge m d = (m-3)*square d + d := by
  simp only [perEdge,square]
  grind

theorem line_moment (m : Int) (degrees : List Int) :
    total (perEdge m) degrees =
      (m-3)*total square degrees + total (fun x => x) degrees := by
  induction degrees with
  | nil => simp [total]
  | cons d ds ih =>
    simp only [total, line_contribution, ih]
    grind

-- The same incident-edge count can be read as a linear functional
-- of the whole deck. The parameters are unnormalized totals.
theorem line_recovery {m s w a b : Int}
    (hw : a=(m-2)*w) (hs : b=(m-3)*s + w) :
    (m-2)*b-a = (m-2)*(m-3)*s := by grind

end Line

#print axioms Gnomon.binary_transfer
#print axioms Gnomon.line_moment
#print axioms Gnomon.line_recovery

section Support
variable {Parent Card : Type}

def privateCard (deck : Parent → List Card) (g : Parent) (c : Card) : Prop :=
  c ∈ deck g ∧ ∀ y, c ∈ deck y → (∀ z ∈ deck y, z ∈ deck g) → y = g

theorem recover_from_support (deck : Parent → List Card) {g y : Parent} {c : Card}
    (hc : privateCard deck g c) (p : ∀ z, z ∈ deck g ↔ z ∈ deck y) : y = g :=
  hc.2 y ((p c).mp hc.1) (fun z hz => (p z).mpr hz)

theorem recover_from_deck (deck : Parent → List Card) {g y : Parent} {c : Card}
    (hc : privateCard deck g c) (p : (deck g).Perm (deck y)) : y = g :=
  recover_from_support deck hc (fun _ => p.mem_iff)

end Support

#print axioms Gnomon.polarization
#print axioms Gnomon.contraction
#print axioms Gnomon.kernel_transfer
#print axioms Gnomon.edge_colour
#print axioms Gnomon.recover_from_deck
end Gnomon

