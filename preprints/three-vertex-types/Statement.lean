import Leaf
import Sharp

/-! Exact formulation on a common finite carrier. No multiplicity or alignment
of the three witnesses. The exceptional pair is specified by graph types.
The universal statement below is a definition, separate from its consequences. -/
open SimpleGraph Reconstruction
namespace ThreeTypes
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 4096

abbrev six := Fin 6
def left : six → six := ![0,0,0,0,1,1]
def right : six → six := ![0,0,0,0,3,4]
abbrev doubleStar := Sharp.graph left
abbrev spider := Sharp.graph right

def exceptional {V : Type} (T G : SimpleGraph V) :=
  Nonempty (doubleStar ≃g T) ∧ Nonempty (spider ≃g G)

/-- The proposed upper bound. The three choices may repeat. -/
def TreeTheorem : Prop := ∀ (V : Type) [Fintype V], 3 ≤ Fintype.card V →
  ∀ T : SimpleGraph V, T.IsTree → ∃ x y z : V, ∀ G : SimpleGraph V,
    G.IsTree → Three T G x y z → Nonempty (T ≃g G) ∨ exceptional T G

def ren : six → six → six := ![
  ![0,4,1,2,3,5], ![4,0,3,5,1,2], ![3,0,5,4,1,2],
  ![3,0,4,5,1,2], ![0,3,1,2,5,4], ![0,3,1,2,4,5]]

theorem exception_cards : VSub doubleStar spider := by
  have e : ∀ x : six, (∀ u v, ren x u = ren x v → u = v) ∧
      ∀ u v, u ≠ x → v ≠ x → (doubleStar.Adj u v ↔ spider.Adj (ren x u) (ren x v)) := by
    decide +kernel
  intro x
  exact ⟨Equiv.ofBijective (ren x) (Finite.injective_iff_bijective.mp (e x).1), (e x).2⟩

theorem energy_iso {V W : Type} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} (f : T ≃g G) :
    energy T = energy G := by
  have dd (a : V) : deg T a = deg G (f a) := by
    apply Fintype.sum_equiv f.toEquiv
    intro b
    change bit T a b = bit G (f a) (f b)
    by_cases h : T.Adj a b
    · have q : G.Adj (f a) (f b) := f.map_adj_iff.mpr h
      simp [bit,h,q]
    · have q : ¬ G.Adj (f a) (f b) := fun e => h (f.map_adj_iff.mp e)
      simp [bit,h,q]
  apply Fintype.sum_equiv f.toEquiv
  intro a
  exact congrArg (fun x : ℕ => x*x) (dd a)

theorem energies : energy doubleStar = 22 ∧ energy spider = 20 := by
  unfold energy moment
  simp only [← count_eq]
  decide +kernel

theorem exception_real : doubleStar.IsTree ∧ spider.IsTree ∧
    VSub doubleStar spider ∧ ¬ Nonempty (doubleStar ≃g spider) := by
  refine ⟨Sharp.tree left (by unfold Sharp.desc; decide +kernel),
    Sharp.tree right (by unfold Sharp.desc; decide +kernel),exception_cards,?_⟩
  rintro ⟨f⟩
  have := energy_iso f
  have := energies
  omega

theorem no_equal_energy_exception {V : Type} [Fintype V] {T G : SimpleGraph V}
    (eq : energy T = energy G) : ¬ exceptional T G := by
  rintro ⟨⟨f⟩,⟨g⟩⟩
  have := energy_iso f
  have := energy_iso g
  have := energies
  omega

/-- Conditional consequence of the proposed bound. -/
theorem energy_version (upper : TreeTheorem) {V : Type} [Fintype V]
    (n : 3 ≤ Fintype.card V) {T : SimpleGraph V} (t : T.IsTree) :
    ∃ x y z, ∀ G : SimpleGraph V, G.IsTree → Three T G x y z →
      energy T = energy G → Nonempty (T ≃g G) := by
  obtain ⟨x,y,z,h⟩ := upper V n T t
  exact ⟨x,y,z,fun G g m e => (h G g m).resolve_right (no_equal_energy_exception e)⟩

theorem single_direction (upper : TreeTheorem) {V : Type} [Fintype V]
    (n : 3 ≤ Fintype.card V) {T G : SimpleGraph V} (t : T.IsTree) (g : G.IsTree)
    (sub : VSub T G) (eq : energy T = energy G) : Nonempty (T ≃g G) := by
  obtain ⟨x,y,z,h⟩ := energy_version upper n t
  exact h G g ⟨sub x,sub y,sub z⟩ eq

end ThreeTypes
#print axioms ThreeTypes.energies
#print axioms ThreeTypes.exception_real
#print axioms ThreeTypes.energy_version
#print axioms ThreeTypes.single_direction
