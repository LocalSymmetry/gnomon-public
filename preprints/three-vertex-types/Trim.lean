import Centroid
import Mathlib.Tactic.Ring

namespace Centroid
open Exchange
open scoped Classical
variable {α : Type} {sz : α → ℕ} {H G : Multiset α} {a b : α}

/-- Equal card histograms after one unit trim. -/
def Step (sz : α → ℕ) (H G : Multiset α) (i j : ℕ) : Prop :=
  ∀ z : ℕ, hist (G.map sz) z - hist (H.map sz) z =
    diff (i+1) i z + diff j (j+1) z

theorem stepOfMatch (h : Match sz H G a) :
    ∃ i j, sz a = i+1 ∧ Step sz H G i j := by
  obtain ⟨u,v,y,p,q,rfl,rfl,c,su,sv⟩ := h
  refine ⟨sz u,sz v,su.symm,?_⟩
  intro z
  have e := congrArg (Multiset.map sz) c
  simp only [Multiset.map_cons] at e ⊢
  rw [← hist_step (p.map sz) (sz u+1) (sz u) z,
      ← hist_step (q.map sz) (sz v) (sz v+1) z, su,sv,e]
  omega

lemma hist_eq {β : Type} {x y : Multiset β} (e : ∀ z, hist x z = hist y z) : x = y := by
  ext z
  exact Int.ofNat_inj.mp (e z)

/-- The negative support of any nonzero discrepancy fixes its trim direction. -/
lemma direction {i j k l : ℕ} (one : Step sz H G i j) (two : Step sz H G k l)
    (ne : H.map sz ≠ G.map sz) : i = k := by
  have d : i ≠ j := by
    intro h
    subst j
    apply ne
    apply hist_eq
    intro z
    have e := one z
    have he : hist (H.map sz) z = hist (G.map sz) z := by
      unfold diff at e
      omega
    exact he
  have e : k ≠ l := by
    intro h
    subst l
    apply ne
    apply hist_eq
    intro z
    have e := two z
    have he : hist (H.map sz) z = hist (G.map sz) z := by
      unfold diff at e
      omega
    exact he
  have w (z : ℕ) : diff (i+1) i z + diff j (j+1) z =
      diff (k+1) k z + diff l (l+1) z := (one z).symm.trans (two z)
  have n (z : ℕ) := no_chain (show i+1 ≠ j+1 by omega) d
    (show i+1 ≠ i by omega) (show j ≠ j+1 by omega) z
  have m (z : ℕ) := no_chain (show k+1 ≠ l+1 by omega) e
    (show k+1 ≠ k by omega) (show l ≠ l+1 by omega) z
  have neg (z : ℕ) : (z=i+1 ∨ z=j) ↔ (z=k+1 ∨ z=l) := by
    rw [← (n z).1,w, (m z).1]
  have pos (z : ℕ) : (z=i ∨ z=j+1) ↔ (z=k ∨ z=l+1) := by
    rw [← (n z).2,w, (m z).2]
  have n1 := (neg (i+1)).mp (.inl rfl)
  have n2 := (neg (k+1)).mpr (.inl rfl)
  have p1 := (pos i).mp (.inl rfl)
  omega

theorem two_sizes (one : Match sz H G a) (two : Match sz H G b)
    (ne : sz a ≠ sz b) : H.map sz = G.map sz := by
  obtain ⟨i,j,si,hi⟩ := stepOfMatch one
  obtain ⟨k,l,sk,hk⟩ := stepOfMatch two
  by_contra d
  have := direction hi hk d
  omega

theorem wide (small : ∀ z ∈ G, sz a ≤ sz z)
    (one : Match sz H G a) (two : Match sz H G b)
    (gap : sz a + 1 < sz b) : H = G := by
  obtain ⟨y,p,rfl,rfl,e⟩ := first small one
  by_cases eq : a = y
  · rw [eq]
  rcases sizes eq e two with w | w
  · subst b; omega
  · omega

end Centroid
#print axioms Centroid.stepOfMatch
#print axioms Centroid.direction
#print axioms Centroid.two_sizes
#print axioms Centroid.wide
