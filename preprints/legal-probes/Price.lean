import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

open Finset Module
noncomputable section
namespace Gnomon.Legal

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- c T counts dimensions that are invisible to all families outside T. -/
def ask (c : Finset J → ℕ) (s : ℕ) (T : Finset J) :=
  if c T = 0 then 0 else c T + s

def mass (n : J → ℕ) (T : Finset J) := ∑ j ∈ T, n j

def Feasible (c : Finset J → ℕ) (s : ℕ) (n : J → ℕ) :=
  ∀ T, ask c s T ≤ mass n T

def Tight (c : Finset J → ℕ) (s : ℕ) (n : J → ℕ) (T : Finset J) :=
  ask c s T = mass n T

def Super (c : Finset J → ℕ) :=
  ∀ A B, c A + c B ≤ c (A ∪ B) + c (A ∩ B)

def Essential (c : Finset J → ℕ) :=
  ∀ T, T.Nonempty → 0 < c T

/-- A disjoint partition, carrying the sum of its demands. -/
inductive Partition (c : Finset J → ℕ) (s : ℕ) : Finset J → ℕ → Prop
  | empty : Partition c s ∅ 0
  | insert {A R : Finset J} {k : ℕ} : A.Nonempty → Disjoint A R →
      Partition c s R k → Partition c s (A ∪ R) (ask c s A + k)

omit [Fintype J] in
theorem lower {c : Finset J → ℕ} {s : ℕ} {n : J → ℕ} (h : Feasible c s n)
    {T : Finset J} {k : ℕ} (p : Partition c s T k) : k ≤ mass n T := by
  induction p with
  | empty => exact Nat.zero_le _
  | @insert A R k _ dis _ ih =>
    unfold mass
    rw [sum_union dis]
    exact Nat.add_le_add (h A) ih

omit [Fintype J] in
lemma tight_union {c : Finset J → ℕ} {s : ℕ} {n : J → ℕ}
    (h : Feasible c s n) (sup : Super c) (ess : Essential c)
    {A B : Finset J} (a : Tight c s n A) (b : Tight c s n B) (e : (A ∩ B).Nonempty) :
    Tight c s n (A ∪ B) := by
  have ha := ess A (e.mono inter_subset_left)
  have hb := ess B (e.mono inter_subset_right)
  have hu := ess (A ∪ B) ((e.mono inter_subset_left).mono subset_union_left)
  have hi := ess _ e
  have u := h (A ∪ B)
  have i := h (A ∩ B)
  have eq : mass n (A ∪ B) + mass n (A ∩ B) = mass n A + mass n B := sum_union_inter
  have w := sup A B
  simp only [Tight,ask,if_neg ha.ne',if_neg hb.ne',if_neg hu.ne',if_neg hi.ne'] at a b u i ⊢
  omega

omit [Fintype J] in
theorem pack {c : Finset J → ℕ} {s : ℕ} {n : J → ℕ} (h : Feasible c s n)
    (sup : Super c) (ess : Essential c) (T : Finset J)
    (cover : ∀ i ∈ T, ∃ A ⊆ T, i ∈ A ∧ Tight c s n A) :
    Partition c s T (mass n T) := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simpa [mass] using (Partition.empty (c:=c) (s:=s))
    let F := T.powerset.filter fun A => i ∈ A ∧ Tight c s n A
    obtain ⟨B,hB,ib,tb⟩ := cover i hi
    have ne : F.Nonempty := ⟨B,mem_filter.mpr ⟨mem_powerset.mpr hB,ib,tb⟩⟩
    obtain ⟨A,hA,big⟩ := exists_max_image F card ne
    obtain ⟨a,ia,ta⟩ := mem_filter.mp hA
    have sub := mem_powerset.mp a
    have ss : T \ A ⊂ T :=
      (ssubset_iff_of_subset sdiff_subset).mpr ⟨i,hi,by simp [ia]⟩
    have smaller : ∀ j ∈ T \ A, ∃ Y ⊆ T \ A, j ∈ Y ∧ Tight c s n Y := by
      intro j hj
      obtain ⟨jt,ja⟩ := mem_sdiff.mp hj
      obtain ⟨Y,ys,jy,ty⟩ := cover j jt
      refine ⟨Y,?_,jy,ty⟩
      intro l hl
      refine mem_sdiff.mpr ⟨ys hl,?_⟩
      intro la
      have tu := tight_union h sup ess ta ty ⟨l,mem_inter.mpr ⟨la,hl⟩⟩
      have b := big _ (mem_filter.mpr ⟨mem_powerset.mpr (union_subset sub ys),
        mem_union_left _ ia,tu⟩)
      have e : A = A ∪ Y := eq_of_subset_of_card_le subset_union_left b
      exact ja (e.symm ▸ (mem_union_right A jy))
    have dis : Disjoint A (T \ A) := disjoint_left.mpr fun _ he he' => (mem_sdiff.mp he').2 he
    have p := Partition.insert ⟨i,ia⟩ dis (ih _ ss smaller)
    unfold Tight at ta
    rw [ta, show mass n A + mass n (T \ A) = mass n (A ∪ T \ A) by
      unfold mass
      rw [sum_union dis], union_sdiff_of_subset sub] at p
    exact p

omit [DecidableEq J] in
/-- A count vector assigning the largest demand to every family is feasible. -/
theorem feasible_some (c : Finset J → ℕ) (z : c ∅ = 0) (s : ℕ) :
    ∃ n, Feasible c s n := by
  classical
  let M := univ.sup (ask c s)
  refine ⟨fun _ => M,?_⟩
  intro T
  rcases T.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp [ask,z]
  have b : ask c s T ≤ M := le_sup (f:=ask c s) (mem_univ T)
  exact le_trans b (single_le_sum (f:=fun _ => M) (fun _ _ => Nat.zero_le _) hi)

omit [Fintype J] in
lemma decrement (n : J → ℕ) (i : J) (pos : 0 < n i) (A : Finset J) :
    mass (fun j => if j = i then n j - 1 else n j) A + (if i ∈ A then 1 else 0) =
      mass n A := by
  unfold mass
  have d : (if i ∈ A then 1 else 0) = ∑ j ∈ A, if j = i then 1 else 0 := by simp
  rw [d,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases e : j = i
  · subst j
    simp
    omega
  simp [e]

/-- An optimal count vector has a tight set through every essential family. -/
theorem tight_cover {c : Finset J → ℕ} {s : ℕ} {n : J → ℕ} (h : Feasible c s n)
    (ess : Essential c)
    (best : ∀ a, Feasible c s a → mass n univ ≤ mass a univ) (i : J) :
    ∃ A ⊆ univ, i ∈ A ∧ Tight c s n A := by
  classical
  have p := h {i}
  have e := ess {i} (singleton_nonempty i)
  simp [ask,e.ne',mass] at p
  have pos : 0 < n i := by omega
  by_contra fail
  let a := fun j => if j = i then n j - 1 else n j
  have fa : Feasible c s a := by
    intro T
    have b := h T
    have diff := decrement n i pos T
    change ask c s T ≤ mass (fun j => if j = i then n j - 1 else n j) T
    by_cases hi : i ∈ T
    · have ne : ask c s T ≠ mass n T := fun ha => fail ⟨T,subset_univ _,hi,ha⟩
      rw [if_pos hi] at diff
      omega
    rw [if_neg hi,add_zero] at diff
    exact b.trans_eq diff.symm
  have x := best a fa
  have y := decrement n i pos univ
  rw [if_pos (mem_univ i)] at y
  unfold a at x
  omega

/-- For supermodular private dimensions and essential families, the minimum
total of the deletion cuts equals the largest sum of disjoint cut demands. -/
theorem partition_price (c : Finset J → ℕ) (z : c ∅ = 0)
    (sup : Super c) (ess : Essential c) (s : ℕ) :
    ∃ n, Feasible c s n ∧ Partition c s univ (mass n univ) ∧
      (∀ a, Feasible c s a → mass n univ ≤ mass a univ) ∧
      (∀ k, Partition c s univ k → k ≤ mass n univ) := by
  classical
  have w : ∃ v, ∃ a, Feasible c s a ∧ mass a univ = v := by
    obtain ⟨a,h⟩ := feasible_some c z s
    exact ⟨_,a,h,rfl⟩
  obtain ⟨n,h,m⟩ := Nat.find_spec w
  have best : ∀ a, Feasible c s a → mass n univ ≤ mass a univ := by
    intro a ha
    rw [m]
    exact Nat.find_min' w ⟨a,ha,rfl⟩
  exact ⟨n,h,pack h sup ess univ (fun i _ => tight_cover h ess best i),best,
    fun _ p => lower h p⟩

#print axioms partition_price

omit [Fintype J] [DecidableEq J] in
/-- After removing up to s scalar readings in T, a cut has enough
remaining readings iff it meets its enlarged demand, including c T = 0. -/
theorem deletion_cut (c : Finset J → ℕ) (s : ℕ) (n : J → ℕ) :
    Feasible c s n ↔ ∀ T, c T ≤ mass n T - s := by
  unfold Feasible ask
  apply forall_congr'
  intro T
  split <;> omega

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- U j is the common kernel of family j on the unresolved space V. -/
def hidden (U : J → Submodule K V) (T : Finset J) : Submodule K V :=
  ⨅ j, ⨅ (_ : j ∉ T), U j

omit [Fintype J] [DecidableEq J] in
lemma mem_hidden {U : J → Submodule K V} {T : Finset J} {x : V} :
    x ∈ hidden U T ↔ ∀ j, j ∉ T → x ∈ U j := by
  simp only [hidden,Submodule.mem_iInf]

omit [Fintype J] [DecidableEq J] in
lemma hidden_mono (U : J → Submodule K V) {S T : Finset J} (h : S ⊆ T) :
    hidden U S ≤ hidden U T := by
  intro x hx
  exact mem_hidden.mpr fun j hj => mem_hidden.mp hx j (fun hs => hj (h hs))

variable [FiniteDimensional K V]

def capacity (U : J → Submodule K V) (T : Finset J) := finrank K (hidden U T)

omit [Fintype J] in
theorem capacity_super (U : J → Submodule K V) : Super (capacity U) := by
  intro A B
  have l : hidden U A ⊓ hidden U B ≤ hidden U (A ∩ B) := by
    intro x hx
    apply mem_hidden.mpr
    intro j hj
    by_cases ja : j ∈ A
    · exact mem_hidden.mp hx.2 j (fun jb => hj (mem_inter.mpr ⟨ja,jb⟩))
    exact mem_hidden.mp hx.1 j ja
  have u : hidden U A ⊔ hidden U B ≤ hidden U (A ∪ B) :=
    sup_le (hidden_mono U subset_union_left) (hidden_mono U subset_union_right)
  unfold capacity
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add (Submodule.finrank_mono u) (Submodule.finrank_mono l)

/-- Equality of the cut allocation minimum and the disjoint certificate
maximum for families that jointly separate and are individually essential. -/
theorem kernel_price (U : J → Submodule K V) (zero : hidden U ∅ = ⊥)
    (needed : ∀ j, hidden U {j} ≠ ⊥) (s : ℕ) :
    ∃ n, (∀ T, capacity U T ≤ mass n T - s) ∧
      Partition (capacity U) s univ (mass n univ) ∧
      ∀ a, (∀ T, capacity U T ≤ mass a T - s) → mass n univ ≤ mass a univ := by
  have z : capacity U ∅ = 0 := Submodule.finrank_eq_zero.mpr zero
  have ess : Essential (capacity U) := by
    rintro T ⟨i,hi⟩
    have p : 0 < finrank K (hidden U {i}) :=
      Nat.pos_of_ne_zero (fun e => needed i (Submodule.finrank_eq_zero.mp e))
    exact lt_of_lt_of_le p (Submodule.finrank_mono (hidden_mono U (singleton_subset_iff.mpr hi)))
  obtain ⟨n,h,cert,best,_⟩ := partition_price (capacity U) z (capacity_super U) ess s
  exact ⟨n,(deletion_cut _ _ _).mp h,cert,fun a ha => best a ((deletion_cut _ _ _).mpr ha)⟩

#print axioms kernel_price

end Gnomon.Legal
