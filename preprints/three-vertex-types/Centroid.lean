import Exchange

/-! Cancellation at an aligned centroid. Include a zero-size empty type
for the result of trimming a singleton branch. -/
open Exchange
open scoped Classical
namespace Centroid

variable {α : Type} {sz : α → ℕ} {H G : Multiset α} {a b x : α}

def Match (sz : α → ℕ) (H G : Multiset α) (a : α) : Prop :=
  ∃ u v b : α, ∃ r t : Multiset α,
    H = a ::ₘ r ∧ G = b ::ₘ t ∧ u ::ₘ r = v ::ₘ t ∧
    sz u + 1 = sz a ∧ sz v + 1 = sz b

lemma first (small : ∀ z ∈ G, sz a ≤ sz z) (m : Match sz H G a) :
    ∃ b r, H = a ::ₘ r ∧ G = b ::ₘ r ∧ sz b = sz a := by
  obtain ⟨u,v,b,r,t,rfl,rfl,eq,su,sv⟩ := m
  have uv : u = v := by
    have hu : u ∈ v ::ₘ t := eq ▸ Multiset.mem_cons_self u r
    rcases Multiset.mem_cons.mp hu with h | h
    · exact h
    have := small u (Multiset.mem_cons_of_mem h)
    omega
  subst v
  have er : r = t := Multiset.cons_inj_right u |>.mp eq
  exact ⟨b,r,rfl,by rw [er],by omega⟩

theorem sizes {r : Multiset α} (ne : a ≠ b) (e : sz b = sz a)
    (m : Match sz (a ::ₘ r) (b ::ₘ r) x) :
    x = a ∨ sz x = sz a + 1 := by
  obtain ⟨u,v,y,p,q,h,g,c,su,sv⟩ := m
  have xu : x ≠ u := by intro eq; subst x; omega
  have vy : v ≠ y := by intro eq; subst y; omega
  have d : ∀ z, diff a b z = diff x u z + diff v y z := by
    intro z
    rw [← hist_step r a b z, ← hist_step p x u z, ← hist_step q v y z, h,g,c]
    omega
  rcases single_diff ne xu vy d with ⟨w,_,_⟩ | ⟨_,_,w⟩
  · exact .inl w
  · subst u; exact .inr (by omega)

theorem narrow (lo : ∀ z ∈ G, sz a ≤ sz z)
    (m : Match sz H G a) (all : ∀ z ∈ H, Match sz H G z) (ne : H ≠ G) :
    ∃ b r, H = a ::ₘ r ∧ G = b ::ₘ r ∧ a ≠ b ∧ sz b = sz a ∧
      ∀ z ∈ H, z = a ∨ sz z = sz a + 1 := by
  obtain ⟨b,r,rfl,rfl,e⟩ := first lo m
  have ab : a ≠ b := by rintro rfl; contradiction
  exact ⟨b,r,rfl,rfl,ab,e,fun z hz => sizes ab e (all z hz)⟩

end Centroid
#print axioms Centroid.first
#print axioms Centroid.sizes
#print axioms Centroid.narrow
