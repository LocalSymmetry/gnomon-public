import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.Ring

/-! All vertex relabellings are independent. A vertex-card map is extended to
the omitted vertices to avoid dependent vertex subtypes. -/
noncomputable section
open SimpleGraph Finset
open scoped Classical
namespace Reconstruction
variable {V : Type} [Fintype V]
def bit (G : SimpleGraph V) (x y : V) : ℕ := if G.Adj x y then 1 else 0

def deg (G : SimpleGraph V) (x : V) := ∑ y, bit G x y

lemma deg_def (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    deg G x = G.degree x := by
  calc
    deg G x = ∑ y, if G.Adj x y then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro y _
      by_cases hy : G.Adj x y <;> simp [bit,hy]
    _ = G.degree x := by
      rw [Finset.sum_boole, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
      rfl

def VMatch (H G : SimpleGraph V) (x : V) (σ : Equiv.Perm V) : Prop :=
  ∀ a b, a ≠ x → b ≠ x → (H.Adj a b ↔ G.Adj (σ a) (σ b))

def VSub (H G : SimpleGraph V) : Prop := ∀ x, ∃ σ, VMatch H G x σ

def residual (H : SimpleGraph V) (x a : V) :=
  ∑ b, if b = x then 0 else bit H a b

lemma vdegree (H : SimpleGraph V) (x a : V) :
    residual H x a + bit H a x = deg H a := by
  unfold residual deg
  have z : ∑ b, (if b = x then bit H a b else 0) = bit H a x := by simp
  conv => lhs; rhs; rw [← z]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  split <;> simp

lemma residual_eq {H G : SimpleGraph V} {x : V} {σ : Equiv.Perm V}
    (h : VMatch H G x σ) {a : V} (ha : a ≠ x) :
    residual H x a = residual G (σ x) (σ a) := by
  apply Fintype.sum_equiv σ
  intro b
  by_cases hb : b = x
  · subst b; simp
  · simp [hb, bit, h a b ha hb]

omit [Fintype V] in
lemma bit_symm (H : SimpleGraph V) (x y : V) : bit H x y = bit H y x := by
  classical
  unfold bit
  simp only [show H.Adj x y ↔ H.Adj y x from ⟨Adj.symm, Adj.symm⟩]

def mass (H : SimpleGraph V) := ∑ a, deg H a

lemma mass_tree {H : SimpleGraph V} (t : H.IsTree) :
    mass H + 2 = 2 * Fintype.card V := by
  classical
  unfold mass
  simp_rw [deg_def]
  rw [H.sum_degrees_eq_twice_card_edges]
  have he := t.card_edgeFinset
  omega

end Reconstruction
namespace Reconstruction
variable {V : Type} [Fintype V]

def obs (H : SimpleGraph V) (x : V) (f : ℕ → ℕ) :=
  ∑ a, if a = x then 0 else f (residual H x a)

lemma obs_eq {H G : SimpleGraph V} {x : V} {σ : Equiv.Perm V}
    (h : VMatch H G x σ) (f : ℕ → ℕ) :
    obs H x f = obs G (σ x) f := by
  apply Fintype.sum_equiv σ
  intro a
  by_cases ha : a = x
  · subst a; simp
  · simp [ha, residual_eq h ha]

def moment (H : SimpleGraph V) (f : ℕ → ℕ) := ∑ a, f (deg H a)
def around (H : SimpleGraph V) (x : V) (g : ℕ → ℕ) :=
  ∑ a, if H.Adj x a then g (residual H x a) else 0

lemma decompose (H : SimpleGraph V) (x : V) (f g : ℕ → ℕ)
    (step : ∀ n, f (n+1) = f n + g n) :
    moment H f = f (deg H x) + obs H x f + around H x g := by
  have z : ∑ a : V, (if a = x then f (deg H a) else 0) = f (deg H x) := by simp
  unfold moment obs around
  rw [← z, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases ha : a = x
  · subst a; simp
  have d := vdegree H x a
  rw [bit_symm] at d
  by_cases h : H.Adj x a
  · simp only [bit, h, if_true] at d
    simp [ha,h,← d,step]
  · simp only [bit, h, if_false, Nat.add_zero] at d
    simp [ha,h,d]

lemma vMass (H : SimpleGraph V) (x : V) :
    mass H = deg H x + obs H x id + deg H x := by
  simpa [moment,mass,around,bit,deg] using
    (decompose H x id (fun _ => 1) (by intro; rfl))

lemma deleted_eq {H G : SimpleGraph V} {x : V} {σ : Equiv.Perm V}
    (massEq : mass H = mass G) (h : VMatch H G x σ) :
    deg H x = deg G (σ x) := by
  rw [vMass H x, vMass G (σ x),obs_eq h] at massEq
  omega

lemma around_leaf {H : SimpleGraph V} {x : V} (h : deg H x = 1) :
    ∃ d, ∀ g, around H x g = g d := by
  classical
  have d : H.degree x = 1 := by rwa [← deg_def]
  obtain ⟨y,hy,uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp d
  have a : ∀ z, H.Adj x z ↔ z = y := fun z => ⟨fun hz => uniq z hz, fun e => e.symm ▸ hy⟩
  exact ⟨residual H x y,fun g => by simp [around,a]⟩

def energy (H : SimpleGraph V) := moment H (fun d => d*d)

theorem leaf_all {H G : SimpleGraph V} {x : V} {σ : Equiv.Perm V}
    (massEq : mass H = mass G) (h : VMatch H G x σ)
    (one : deg H x = 1) (equal : energy H = energy G)
    (f g : ℕ → ℕ) (step : ∀ n, f (n+1) = f n + g n) :
    moment H f = moment G f := by
  have d := deleted_eq massEq h
  obtain ⟨a,ha⟩ := around_leaf one
  obtain ⟨b,hb⟩ := around_leaf (show deg G (σ x) = 1 from d.symm.trans one)
  have sq : ∀ n : ℕ, (n+1)*(n+1) = n*n + (2*n+1) := by intro; ring
  unfold energy at equal
  rw [decompose H x _ (fun n => 2*n+1) sq, decompose G (σ x) _ (fun n => 2*n+1) sq,
    ha, hb, d, obs_eq h] at equal
  have e : a = b := by omega
  rw [decompose H x f g step,decompose G (σ x) f g step,ha,hb,e,d,obs_eq h]

def tailFn (i d : ℕ) := if i < d then 1 else 0
def atom (i d : ℕ) := if i = d then 1 else 0
lemma tail_step (i n : ℕ) : tailFn i (n+1) = tailFn i n + atom i n := by
  unfold tailFn atom
  split_ifs <;> omega

theorem vertex_tree {H G : SimpleGraph V} [Nontrivial V]
    (ht : H.IsTree) (gt : G.IsTree) (sub : VSub H G) (e : energy H = energy G) :
    (∀ i, moment H (tailFn i) = moment G (tailFn i)) ∧
    ∀ x σ, VMatch H G x σ → deg H x = deg G (σ x) ∧
      ∀ i, around H x (atom i) = around G (σ x) (atom i) := by
  classical
  have m : mass H = mass G := by
    have h := mass_tree ht
    have g := mass_tree gt
    omega
  obtain ⟨a,ha⟩ := ht.exists_vert_degree_one_of_nontrivial
  obtain ⟨p,hp⟩ := sub a
  have all := fun i => leaf_all m hp ((deg_def H a).trans ha) e _ _ (tail_step i)
  refine ⟨all,fun x σ h => ⟨deleted_eq m h,?_⟩⟩
  intro i
  have c := all i
  rw [decompose H x _ _ (tail_step i),decompose G (σ x) _ _ (tail_step i),
      deleted_eq m h,obs_eq h] at c
  exact Nat.add_left_cancel c

end Reconstruction

#print axioms Reconstruction.vertex_tree

