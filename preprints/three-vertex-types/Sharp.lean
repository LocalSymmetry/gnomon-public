import VertexTree
import Mathlib.Data.Fin.VecNotation

/-! Explicit lower bound for the number of unmarked vertex card types. -/
namespace Sharp
open SimpleGraph Reconstruction
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 10000
abbrev V := Fin 10

section
variable {k : ℕ}


def graph (p : (Fin (k+1)) → (Fin (k+1))) : SimpleGraph (Fin (k+1)) where
  Adj i j := (i < j ∧ p j = i) ∨ (j < i ∧ p i = j)
  symm := by constructor; intro i j h; exact h.symm
  loopless := ⟨by intro i h; rcases h with h|h <;> exact lt_irrefl _ h.1⟩

instance (p : (Fin (k+1)) → (Fin (k+1))) : DecidableRel (graph p).Adj :=
  fun i j => inferInstanceAs (Decidable ((i < j ∧ p j = i) ∨ (j < i ∧ p i = j)))

def desc (p : (Fin (k+1)) → (Fin (k+1))) := ∀ i : (Fin (k+1)), i ≠ 0 → p i < i

theorem tree (p : (Fin (k+1)) → (Fin (k+1))) (h : desc p) : (graph p).IsTree := by
  have reach (i : (Fin (k+1))) : (graph p).Reachable 0 i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases e : i = 0
      · subst i; exact .rfl
      have lt := h i e
      have edge : (graph p).Adj (p i) i := .inl ⟨lt,rfl⟩
      exact (ih (p i) lt).trans edge.reachable
  have conn : (graph p).Connected := by
    constructor
    exact fun i j => (reach i).symm.trans (reach j)
  rw [isTree_iff_connected_and_card]
  refine ⟨conn, le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one⟩
  let f : Fin k → (graph p).edgeSet :=
    fun i => ⟨s(p i.succ,i.succ), show (graph p).Adj (p i.succ) i.succ from
      .inl ⟨h i.succ (Fin.succ_ne_zero _),rfl⟩⟩
  have onto : Function.Surjective f := by
    rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      change (graph p).Adj a b at he
      rcases he with ⟨lt,rfl⟩ | ⟨lt,rfl⟩
      · cases b using Fin.cases with
        | zero => exact (not_lt_of_ge (Fin.zero_le _) lt).elim
        | succ t => exact ⟨t,rfl⟩
      · cases a using Fin.cases with
        | zero => exact (not_lt_of_ge (Fin.zero_le _) lt).elim
        | succ t => exact ⟨t,Subtype.ext (Sym2.eq_swap)⟩
  have bound := Nat.card_le_card_of_surjective _ onto
  simp only [Nat.card_fin] at bound ⊢
  omega

end

def p0 : V → V := ![0,0,0,2,0,4,1,6,1,8]
def p1 : V → V := ![0,0,1,2,3,0,5,6,5,8]
def p2 : V → V := ![0,0,1,2,1,4,0,6,7,0]
def p3 : V → V := ![0,0,1,2,1,0,5,6,0,8]

def mat1 : V → V → V := ![
  ![5,2,6,7,8,9,1,0,3,4],
  ![2,5,1,0,3,4,6,7,8,9],
  ![0,5,3,4,1,2,8,9,6,7],
  id,
  ![0,5,1,2,3,4,8,9,6,7],
  id,
  ![5,0,6,7,8,9,3,4,1,2],
  id,
  ![5,0,6,7,8,9,1,2,3,4],
  id]

def mat2 : V → V → V := ![
  ![1,6,2,3,4,5,0,9,7,8],
  ![6,1,0,9,7,8,2,3,4,5],
  id,
  ![0,1,9,8,6,7,4,5,2,3],
  id,
  ![0,1,6,7,9,8,4,5,2,3],
  id,
  ![1,0,2,3,4,5,9,8,6,7],
  id,
  ![1,0,2,3,4,5,6,7,9,8]]

def mat3 : V → V → V := ![
  id,
  id,
  ![5,0,2,3,6,7,1,4,8,9],
  ![1,0,4,7,2,3,8,9,5,6],
  ![5,0,6,7,2,3,1,4,8,9],
  ![1,0,2,3,4,7,8,9,5,6],
  ![0,5,1,4,8,9,2,3,6,7],
  ![0,1,5,6,8,9,4,7,2,3],
  ![0,5,1,4,8,9,6,7,2,3],
  ![0,1,5,6,8,9,2,3,4,7]]

/-- Types indexed by the degree of the missing vertex in the balanced tree. -/
def tag : V → ℕ := ![3,3,2,1,2,1,2,1,2,1]

abbrev Check (p : V → V) (i : ℕ) (m : V → V → V) :=
  ∀ x : V, tag x ≠ i →
    (∀ u v, m x u = m x v → u = v) ∧
    ∀ u v, u ≠ x → v ≠ x → ((graph p0).Adj u v ↔ (graph p).Adj (m x u) (m x v))

theorem checks : Check p1 1 mat1 ∧ Check p2 2 mat2 ∧ Check p3 3 mat3 := by
  refine ⟨?_,?_,?_⟩ <;> unfold Check <;> decide +kernel

theorem trees : (graph p0).IsTree ∧ (graph p1).IsTree ∧
    (graph p2).IsTree ∧ (graph p3).IsTree := by
  exact ⟨tree _ (by unfold desc; decide +kernel),tree _ (by unfold desc; decide +kernel),
         tree _ (by unfold desc; decide +kernel),tree _ (by unfold desc; decide +kernel)⟩

abbrev forks (p : V → V) (i j : V) := ∃ a b : V,
  a ≠ b ∧ a ≠ j ∧ b ≠ j ∧ (graph p).Adj i a ∧ (graph p).Adj i b ∧
  (∃ c, c ≠ i ∧ (graph p).Adj a c) ∧ (∃ d, d ≠ i ∧ (graph p).Adj b d)

abbrev hasPair (p : V → V) := ∃ i j, (graph p).Adj i j ∧ forks p i j ∧ forks p j i

theorem noPairs : ¬ hasPair p1 ∧ ¬ hasPair p2 ∧ ¬ hasPair p3 := by
  refine ⟨?_,?_,?_⟩ <;> unfold hasPair forks <;> decide +kernel

lemma noIso {p : V → V} (h : ¬ hasPair p) : ¬Nonempty (graph p0 ≃g graph p) := by
  rintro ⟨f⟩
  apply h
  have aux (i j : V) (q : forks p0 i j) : forks p (f i) (f j) := by
    obtain ⟨a,b,ab,aj,bj,ia,ib,⟨c,ci,ac⟩,⟨d,di,bd⟩⟩ := q
    exact ⟨f a,f b, f.injective.ne ab, f.injective.ne aj, f.injective.ne bj,
      f.map_adj_iff.mpr ia, f.map_adj_iff.mpr ib, ⟨f c,f.injective.ne ci,f.map_adj_iff.mpr ac⟩,
      ⟨f d,f.injective.ne di,f.map_adj_iff.mpr bd⟩⟩
  exact ⟨f 0,f 1,f.map_adj_iff.mpr (by decide),aux 0 1 (by unfold forks; decide +kernel),
    aux 1 0 (by unfold forks; decide +kernel)⟩

lemma matchOfCheck {p : V → V} {i : ℕ} {m : V → V → V} (h : Check p i m)
    {x : V} (e : tag x ≠ i) : ∃ σ, VMatch (graph p0) (graph p) x σ :=
  ⟨Equiv.ofBijective (m x) (Finite.injective_iff_bijective.mp (h x e).1), (h x e).2⟩

theorem sharp : ∃ H : SimpleGraph V, H.IsTree ∧ ∀ x y : V,
    ∃ G : SimpleGraph V, G.IsTree ∧ ¬Nonempty (H ≃g G) ∧
      (∃ σ, VMatch H G x σ) ∧ (∃ τ, VMatch H G y τ) := by
  refine ⟨graph p0,trees.1,?_⟩
  intro x y
  by_cases a : tag x ≠ 1 ∧ tag y ≠ 1
  · exact ⟨graph p1,trees.2.1,noIso noPairs.1,matchOfCheck checks.1 a.1,matchOfCheck checks.1 a.2⟩
  by_cases b : tag x ≠ 2 ∧ tag y ≠ 2
  · exact ⟨graph p2,trees.2.2.1,noIso noPairs.2.1,matchOfCheck checks.2.1 b.1,matchOfCheck checks.2.1 b.2⟩
  exact ⟨graph p3,trees.2.2.2,noIso noPairs.2.2,matchOfCheck checks.2.2 (by omega),
    matchOfCheck checks.2.2 (by omega)⟩

end Sharp
#print axioms Sharp.tree
#print axioms Sharp.checks
#print axioms Sharp.noPairs
#print axioms Sharp.sharp
