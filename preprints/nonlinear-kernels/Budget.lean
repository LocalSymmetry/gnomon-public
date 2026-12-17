import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Module Finset
noncomputable section
namespace Gnomon

/-! The budget for additional observation families on a finite set.
The field is arbitrary. A family is specified by its kernel U.
Coordinates are multiplied before observing. -/

namespace Budget

variable {I J K : Type*} [DecidableEq I] [Field K]

def block (K : Type*) [Field K] (S : Finset I) : Submodule K (I → K) where
  carrier := {x | ∀ i, i ∉ S → x i = 0}
  zero_mem' := by intro i _; rfl
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi,hy i hi]
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

omit [DecidableEq I] in
lemma block_mono {S T : Finset I} (h : S ⊆ T) : block K S ≤ block K T :=
  fun _ hx i hi => hx i (fun e => hi (h e))

lemma block_union (S T : Finset I) : block K (S ∪ T) = block K S ⊔ block K T := by
  refine le_antisymm ?_ (sup_le (block_mono subset_union_left) (block_mono subset_union_right))
  intro x hx
  let y : I → K := fun i => if i ∈ S then x i else 0
  refine Submodule.mem_sup.mpr ⟨y,?_,x-y,?_,by simp⟩
  · intro i hi
    simp [y,hi]
  intro i hi
  by_cases e : i ∈ S
  · simp [y,e]
  simp [y,e,hx i (by simp [e,hi])]

lemma dim_block (S : Finset I) : finrank K (block K S) = S.card := by
  let e : block K S ≃ₗ[K] (↥S → K) :=
    { toFun := fun x i => x.val i.val
      invFun := fun x => ⟨fun i => if h : i ∈ S then x ⟨i,h⟩ else 0,by intro i hi; simp [hi]⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        by_cases h : i ∈ S
        · simp [h]
        · simp [h,x.property i h]
      right_inv := by intro x; funext i; simp [i.property]
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  rw [e.finrank_eq,finrank_pi,Fintype.card_coe]

def short (U : Submodule K (I → K)) (S : Finset I) := U ⊓ block K S

def rk (U : Submodule K (I → K)) (S : Finset I) :=
  finrank K ((block K S).map U.mkQ)

variable [Fintype I]

omit [DecidableEq I] in
lemma split_dim {V : Type*} [AddCommGroup V] [Module K V] (f : (I → K) →ₗ[K] V)
    (P : Submodule K (I → K)) :
    finrank K (P.map f) + finrank K (LinearMap.ker f ⊓ P : Submodule K (I → K)) = finrank K P := by
  have h := (f.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,← Submodule.finrank_map_subtype_eq P, LinearMap.ker_domRestrict,
    Submodule.map_comap_eq, Submodule.range_subtype] at h
  rw [inf_comm]
  exact h

lemma rk_add (U : Submodule K (I → K)) (S : Finset I) :
    rk U S + finrank K (short U S) = S.card := by
  have h := split_dim U.mkQ (block K S)
  rw [Submodule.ker_mkQ,dim_block] at h
  exact h

omit [DecidableEq I] in
lemma rk_mono (U : Submodule K (I → K)) {S T : Finset I} (h : S ⊆ T) : rk U S ≤ rk U T :=
  Submodule.finrank_mono (Submodule.map_mono (block_mono h))

lemma rk_sub (U : Submodule K (I → K)) (S T : Finset I) :
    rk U (S ∪ T) + rk U (S ∩ T) ≤ rk U S + rk U T := by
  unfold rk
  rw [block_union,Submodule.map_sup,← Submodule.finrank_sup_add_finrank_inf_eq
    ((block K S).map U.mkQ) ((block K T).map U.mkQ)]
  apply Nat.add_le_add_left
  apply Submodule.finrank_mono
  exact le_inf (Submodule.map_mono (block_mono inter_subset_left))
    (Submodule.map_mono (block_mono inter_subset_right))

variable [Fintype J]

def total (U : J → Submodule K (I → K)) (P : J → Finset I) (S : Finset I) :=
  ∑ j, rk (U j) (P j ∪ S)

def cost (P : J → Finset I) := ∑ j, (P j).card

def Apart (P : J → Finset I) := ∀ i j l, i ∈ P j → i ∈ P l → j = l

def Independent (U : J → Submodule K (I → K)) (P : J → Finset I) :=
  ∀ j, rk (U j) (P j) = (P j).card

def Fits (U : J → Submodule K (I → K)) (P : J → Finset I) (X : Finset I) (k : ℕ) :=
  ∀ S ⊆ X, S.card + cost P ≤ k + total U P S

lemma total_sub (U : J → Submodule K (I → K)) (P : J → Finset I) (S T : Finset I) :
    total U P (S ∪ T) + total U P (S ∩ T) ≤ total U P S + total U P T := by
  unfold total
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have h := rk_sub (U j) (P j ∪ S) (P j ∪ T)
  rw [show P j ∪ S ∪ (P j ∪ T) = P j ∪ (S ∪ T) by ext; simp; tauto,
      show (P j ∪ S) ∩ (P j ∪ T) = P j ∪ S ∩ T by ext; simp; tauto] at h
  exact h

lemma tight_union {U : J → Submodule K (I → K)} {P : J → Finset I} {X S T : Finset I}
    {k : ℕ} (fit : Fits U P X k) (s : S ⊆ X) (t : T ⊆ X)
    (hs : S.card + cost P = k + total U P S) (ht : T.card + cost P = k + total U P T) :
    (S ∪ T).card + cost P = k + total U P (S ∪ T) := by
  have hu := fit _ (union_subset s t)
  have hi := fit _ (inter_subset_left.trans s : S ∩ T ⊆ X)
  have h := total_sub U P S T
  have he := card_union_add_card_inter S T
  omega

lemma shrinks (U : Submodule K (I → K)) {A B : Finset I} (h : A ⊆ B) (x : I)
    (incr : rk U B < rk U (insert x B)) :
    rk U A < rk U (insert x A) := by
  have hs := rk_sub U (insert x A) B
  have l : A ⊆ insert x A ∩ B := subset_inter (subset_insert _ _) h
  have lr := rk_mono U l
  rw [insert_union,union_eq_right.mpr h] at hs
  omega

variable [DecidableEq J]

def put (P : J → Finset I) (j : J) (x : I) (l : J) := if l = j then insert x (P l) else P l

omit [Fintype I] in
lemma total_put (U : J → Submodule K (I → K)) (P : J → Finset I) (j : J) (x : I)
    (S : Finset I) : total U (put P j x) S + rk (U j) (P j ∪ S) =
      total U P S + rk (U j) (insert x (P j ∪ S)) := by
  unfold total
  rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add univ
    (fun l => rk (U l) (P l ∪ S)) (mem_univ j)]
  have e : ∑ l ∈ univ.erase j, rk (U l) (put P j x l ∪ S) =
      ∑ l ∈ univ.erase j, rk (U l) (P l ∪ S) := by
    exact sum_congr rfl (fun l hl => by simp [put,(mem_erase.mp hl).1])
  rw [e]
  simp [put,insert_union,add_right_comm]

omit [Fintype I] in
lemma cost_put (P : J → Finset I) (j : J) (x : I) (hx : x ∉ P j) :
    cost (put P j x) = cost P + 1 := by
  unfold cost
  rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add univ
    (fun l => (P l).card) (mem_univ j)]
  have e : ∑ l ∈ univ.erase j, (put P j x l).card = ∑ l ∈ univ.erase j, (P l).card :=
    sum_congr rfl (fun l hl => by simp [put,(mem_erase.mp hl).1])
  rw [e]
  simp [put,card_insert_of_notMem hx,add_assoc]

/-- Either spend one unit of slack on x or assign x to a family with a rank
increment on every tight subset of the remaining coordinates. -/
lemma step {U : J → Submodule K (I → K)} {P : J → Finset I} {X : Finset I} {x : I}
    {k : ℕ} (hx : x ∈ X) (fit : Fits U P X k) (free : ∀ j, x ∉ P j)
    (ind : Independent U P) :
    (0 < k ∧ Fits U P (X.erase x) (k-1)) ∨
    ∃ j, Independent U (put P j x) ∧ Fits U (put P j x) (X.erase x) k := by
  let Z := X.erase x
  let T := Z.powerset.filter fun S => S.card + cost P = k + total U P S
  have sub : Z ⊆ X := erase_subset _ _
  by_cases ex : T.Nonempty
  · right
    obtain ⟨M,hm,big⟩ := exists_max_image T card ex
    obtain ⟨m,eq⟩ := mem_filter.mp hm
    have mz : M ⊆ Z := mem_powerset.mp m
    have mx := mz.trans sub
    have out : x ∉ M := fun h => notMem_erase _ _ (mz h)
    have grow : total U P M < total U P (insert x M) := by
      have b := fit _ (insert_subset_iff.mpr ⟨hx,mx⟩)
      rw [card_insert_of_notMem out] at b
      omega
    have exj : ∃ j, rk (U j) (P j ∪ M) < rk (U j) (insert x (P j ∪ M)) := by
      by_contra! fail
      exact grow.not_ge (sum_le_sum (fun j _ => by rw [union_insert]; exact fail j))
    obtain ⟨j,g⟩ := exj
    refine ⟨j,?_,?_⟩
    · intro l
      by_cases e : l = j
      · subst l
        have b := shrinks (U j) subset_union_left x g
        rw [ind j] at b
        have w := rk_add (U j) (insert x (P j))
        rw [card_insert_of_notMem (free j)] at w
        simp only [put,if_true,card_insert_of_notMem (free j)]
        omega
      simpa [put,e] using ind l
    intro S sz
    have sx := sz.trans sub
    have ok := fit S sx
    rw [cost_put P j x (free j)]
    have d := total_put U P j x S
    by_cases t : S.card + cost P = k + total U P S
    · have u := tight_union fit mx sx eq t
      have bound := big _ (mem_filter.mpr ⟨mem_powerset.mpr (union_subset mz sz),u⟩)
      have sm : S ⊆ M := by
        have h := eq_of_subset_of_card_le subset_union_left bound
        exact h.symm ▸ (subset_union_right : S ⊆ M ∪ S)
      have b := shrinks (U j) (union_subset_union (Subset.refl (P j)) sm) x g
      omega
    have b := rk_mono (U j) (subset_insert x (P j ∪ S))
    omega
  left
  have strict (S : Finset I) (sz : S ⊆ Z) : S.card + cost P < k + total U P S :=
    lt_of_le_of_ne (fit S (sz.trans sub)) fun e =>
      ex ⟨S,mem_filter.mpr ⟨mem_powerset.mpr sz,e⟩⟩
  have b := strict ∅ (empty_subset _)
  have w : total U P ∅ = cost P := by simp [total,cost,ind _]
  rw [w,card_empty] at b
  exact ⟨by omega,fun S sz => by have h := strict S sz; omega⟩

omit [Fintype I] [Fintype J] in
lemma mem_put {P : J → Finset I} {j l : J} {x i : I} :
    i ∈ put P j x l ↔ (i = x ∧ l = j) ∨ i ∈ P l := by
  by_cases e : l = j <;> simp [put,e]

theorem pack (U : J → Submodule K (I → K)) (X : Finset I) (P : J → Finset I) (k : ℕ)
    (ind : Independent U P) (dis : Apart P) (free : ∀ i ∈ X, ∀ j, i ∉ P j)
    (fit : Fits U P X k) :
    ∃ (Q : J → Finset I) (R : Finset I), Independent U Q ∧ Apart Q ∧ R.card ≤ k ∧
      ∀ i, (i ∈ X ∨ ∃ j, i ∈ P j) → i ∈ R ∨ ∃ j, i ∈ Q j := by
  induction X using Finset.strongInductionOn generalizing P k with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨P,∅,ind,dis,by simp,fun i hi => Or.inr (hi.resolve_left (notMem_empty _))⟩
    rcases step hx fit (free x hx) ind with ⟨pos,skip⟩|⟨j,ind',assign⟩
    · obtain ⟨Q,R,hq,dq,cov,all⟩ := ih _ (erase_ssubset hx) P _ ind dis
        (fun i hi => free i (mem_erase.mp hi).2) skip
      refine ⟨Q,insert x R,hq,dq,?_,?_⟩
      · have := card_insert_le x R
        omega
      intro i hi
      by_cases e : i = x
      · exact Or.inl (mem_insert.mpr (Or.inl e))
      have old := all i (hi.imp_left (fun h => mem_erase.mpr ⟨e,h⟩))
      exact old.imp_left (fun h => mem_insert.mpr (Or.inr h))
    have ap : Apart (put P j x) := by
      intro i l m hl hm
      rcases mem_put.mp hl with ⟨rfl,rfl⟩|h
      · rcases mem_put.mp hm with he|he
        · exact he.2.symm
        exact (free _ hx _ he).elim
      rcases mem_put.mp hm with ⟨rfl,_⟩|he
      · exact (free _ hx _ h).elim
      exact dis i l m h he
    have fr : ∀ i ∈ X.erase x, ∀ l, i ∉ put P j x l := by
      intro i hi l he
      obtain ⟨ne,m⟩ := mem_erase.mp hi
      exact (mem_put.mp he).elim (fun h => ne h.1) (free i m l)
    obtain ⟨Q,R,hq,dq,cov,all⟩ := ih _ (erase_ssubset hx) _ k ind' ap fr assign
    refine ⟨Q,R,hq,dq,cov,fun i hi => all i ?_⟩
    rcases hi with h|⟨l,hl⟩
    · by_cases e : i = x
      · exact Or.inr ⟨j,mem_put.mpr (Or.inl ⟨e,rfl⟩)⟩
      exact Or.inl (mem_erase.mpr ⟨e,h⟩)
    exact Or.inr ⟨l,mem_put.mpr (Or.inr hl)⟩

omit [DecidableEq J] in
/-- A finite matroid union certificate, allowing k uncovered coordinates. -/
theorem partition (U : J → Submodule K (I → K)) (k : ℕ)
    (h : ∀ S : Finset I, S.card ≤ k + ∑ j, rk (U j) S) :
    ∃ (P : J → Finset I) (R : Finset I), Independent U P ∧ Apart P ∧ R.card ≤ k ∧
      ∀ i, i ∈ R ∨ ∃ j, i ∈ P j := by
  classical
  let P : J → Finset I := fun _ => ∅
  have ind : Independent U P := by
    intro j
    have b := rk_add (U j) ∅
    rw [card_empty] at b
    exact Nat.eq_zero_of_add_eq_zero_right b
  have fit : Fits U P univ k := fun S _ => by simpa [cost,P,total] using h S
  obtain ⟨Q,R,i,d,c,g⟩ := pack U univ P k ind (by simp [Apart,P]) (by simp [P]) fit
  exact ⟨Q,R,i,d,c,fun x => g x (Or.inl (mem_univ x))⟩

#print axioms partition

/-! Realization by diagonal observations. -/

def residual (L : Submodule K (I → K)) (U : J → Submodule K (I → K)) (g : J → I → K)
    (F : Finset J) := L ⊓ ⨅ j ∈ F, (U j).comap (LinearMap.mulLeft K (g j))

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma mem_residual {L : Submodule K (I → K)} {U : J → Submodule K (I → K)} {g : J → I → K}
    {F : Finset J} {x : I → K} :
    x ∈ residual L U g F ↔ x ∈ L ∧ ∀ j ∈ F, g j * x ∈ U j := by
  simp [residual,Submodule.mem_iInf,Submodule.mem_comap]

omit [DecidableEq I] in
lemma one_loss (P U : Submodule K (I → K)) (g : I → K)
    (S : Finset I) (p : P ≤ block K S) :
    finrank K P ≤ finrank K (U.comap (LinearMap.mulLeft K g) ⊓ P : Submodule K (I → K)) +
      rk U S := by
  let d := LinearMap.mulLeft K g
  have b : P.map d ≤ block K S := by
    rintro _ ⟨x,hx,rfl⟩ i hi
    change g i * x i = 0
    rw [p hx i hi,mul_zero]
  have e := split_dim (U.mkQ.comp d) P
  rw [LinearMap.ker_comp,Submodule.ker_mkQ,add_comm] at e
  rw [← e]
  apply Nat.add_le_add_left
  apply Submodule.finrank_mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨d x,b ⟨x,hx,rfl⟩,rfl⟩

omit [DecidableEq I] [Fintype J] in
lemma loss_bound (L : Submodule K (I → K)) (U : J → Submodule K (I → K))
    (g : J → I → K) (S : Finset I) (F : Finset J) (h : L ≤ block K S) :
    finrank K L ≤ finrank K (residual L U g F) + ∑ j ∈ F, rk (U j) S := by
  induction F using Finset.induction_on with
  | empty =>
    have z : residual L U g ∅ = L := by ext; simp [mem_residual]
    rw [z]
    simp
  | @insert j F hj ih =>
    have z : residual L U g (insert j F) =
        (U j).comap (LinearMap.mulLeft K (g j)) ⊓ residual L U g F := by
      ext x
      simp only [mem_residual,Submodule.mem_inf,Submodule.mem_comap,forall_mem_insert,
        LinearMap.mulLeft_apply]
      tauto
    have b := one_loss (residual L U g F) (U j) (g j) S (le_trans inf_le_left h)
    rw [z,sum_insert hj]
    omega

omit [DecidableEq I] [DecidableEq J] in
theorem necessary (L : Submodule K (I → K)) (U : J → Submodule K (I → K))
    (g : J → I → K) (S : Finset I) :
    finrank K (short L S) ≤ finrank K (residual L U g univ) + ∑ j, rk (U j) S := by
  classical
  have b := loss_bound (short L S) U g S univ inf_le_right
  have m : residual (short L S) U g univ ≤ residual L U g univ :=
    inf_le_inf_right _ inf_le_left
  exact le_trans b (Nat.add_le_add_right (Submodule.finrank_mono m) _)

omit [DecidableEq I] in
lemma read_zero {U : Submodule K (I → K)} {S : Finset I} (full : rk U S = S.card)
    {x : I → K} (hx : x ∈ U) (supp : x ∈ block K S) : x = 0 := by
  classical
  have w := rk_add U S
  have zero : short U S = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have mem : x ∈ short U S := ⟨hx,supp⟩
  rwa [zero,Submodule.mem_bot] at mem

omit [DecidableEq I] in
lemma dim_by_values (P : Submodule K (I → K)) (R : Finset I)
    (h : ∀ x ∈ P, (∀ i ∈ R, x i = 0) → x = 0) : finrank K P ≤ R.card := by
  let f : P →ₗ[K] (↥R → K) :=
    { toFun := fun x i => x.val i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h _ (P.sub_mem x.property y.property)
    intro i hi
    exact sub_eq_zero.mpr (congrFun eq ⟨i,hi⟩)
  simpa only [finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective inj

def masks (K : Type*) [Field K] (P : J → Finset I) (j : J) (i : I) : K :=
  if i ∈ P j then 1 else 0

omit [DecidableEq J] in
/-- Given any support bounds, disjoint binary masks attain them. The original
observations with kernel L are always present and are never masked. -/
theorem sufficient (L : Submodule K (I → K)) (U : J → Submodule K (I → K)) (k : ℕ)
    (h : ∀ S : Finset I, finrank K (short L S) ≤ k + ∑ j, rk (U j) S) :
    ∃ P : J → Finset I, Apart P ∧ finrank K (residual L U (masks K P) univ) ≤ k := by
  let V : Option J → Submodule K (I → K) := fun o => Option.elim o L U
  have bound (S : Finset I) : S.card ≤ k + ∑ o, rk (V o) S := by
    rw [Fintype.sum_option]
    change S.card ≤ k + (rk L S + ∑ j, rk (U j) S)
    have a := rk_add L S
    have b := h S
    omega
  obtain ⟨Q,R,ind,ap,small,cover⟩ := partition V k bound
  let P : J → Finset I := fun j => Q (some j)
  refine ⟨P,fun i j l hj hl => Option.some.inj (ap i (some j) (some l) hj hl),?_⟩
  apply le_trans _ small
  apply dim_by_values
  intro x hx van
  obtain ⟨base,resp⟩ := mem_residual.mp hx
  have gone (j : J) (i : I) (hi : i ∈ P j) : x i = 0 := by
    have supp : masks K P j * x ∈ block K (P j) := by
      intro l hl
      simp [masks,hl]
    have z := read_zero (U:=U j) (S:=P j) (ind (some j)) (resp j (mem_univ j)) supp
    simpa [masks,hi] using congrFun z i
  apply read_zero (U:=L) (S:=Q none) (ind none) base
  intro i hi
  rcases cover i with e|⟨o,ho⟩
  · exact van i e
  cases o with
  | none => exact (hi ho).elim
  | some j => exact gone j i ho

#print axioms necessary
#print axioms sufficient

/-- The optimal residual dimension, written with truncated subtraction.
The empty support gives zero even if every other support has a surplus. -/
def deficit (L : Submodule K (I → K)) (U : J → Submodule K (I → K)) :=
  univ.sup fun S : Finset I => finrank K (short L S) - ∑ j, rk (U j) S

omit [DecidableEq J] in
theorem minimax (L : Submodule K (I → K)) (U : J → Submodule K (I → K)) :
    (∀ g : J → I → K, deficit L U ≤ finrank K (residual L U g univ)) ∧
    ∃ P : J → Finset I, Apart P ∧ finrank K (residual L U (masks K P) univ) = deficit L U := by
  have lower (g : J → I → K) : deficit L U ≤ finrank K (residual L U g univ) := by
    apply Finset.sup_le
    intro S _
    exact Nat.sub_le_iff_le_add.mpr (necessary L U g S)
  have upper (S : Finset I) : finrank K (short L S) ≤ deficit L U + ∑ j, rk (U j) S := by
    apply Nat.sub_le_iff_le_add.mp
    exact Finset.le_sup (f:=fun T => finrank K (short L T) - ∑ j, rk (U j) T) (mem_univ S)
  obtain ⟨P,dis,w⟩ := sufficient L U (deficit L U) upper
  exact ⟨lower,P,dis,le_antisymm w (lower _)⟩

omit [DecidableEq J] in
theorem budget_iff (L U : Submodule K (I → K)) (q : ℕ) :
    (∃ g : Fin q → I → K, residual L (fun _ => U) g univ = ⊥) ↔
    ∀ S : Finset I, finrank K (short L S) ≤ q * rk U S := by
  constructor
  · rintro ⟨g,eq⟩ S
    have h := necessary L (fun _ => U) g S
    rw [eq,finrank_bot] at h
    simpa using h
  · intro h
    obtain ⟨P,_,w⟩ := sufficient L (fun _ : Fin q => U) 0 (by simpa using h)
    exact ⟨masks K P,Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero w)⟩

omit [DecidableEq I] [DecidableEq J] [Fintype I] in
theorem perturb (L : Submodule K (I → K)) (U : J → Submodule K (I → K))
    (g : J → I → K) (base : ∀ j, L ≤ U j) {ε : K} (nz : ε ≠ 0) :
    residual L U (fun j i => 1 + ε * g j i) univ = residual L U g univ := by
  ext x
  rw [mem_residual,mem_residual]
  have eq (j : J) : (fun i => 1 + ε * g j i) * x = x + ε • (g j * x) := by
    funext i
    simp [add_mul,mul_assoc]
  constructor
  · rintro ⟨hx,b⟩
    refine ⟨hx,fun j _ => ?_⟩
    have w := b j (mem_univ _)
    rw [eq] at w
    have z := (U j).sub_mem w (base j hx)
    rw [add_sub_cancel_left] at z
    simpa [smul_smul,nz] using (U j).smul_mem ε⁻¹ z
  · rintro ⟨hx,b⟩
    refine ⟨hx,fun j hj => ?_⟩
    rw [eq]
    exact (U j).add_mem (base j hx) ((U j).smul_mem _ (b j hj))

#print axioms minimax
#print axioms budget_iff
#print axioms perturb

end Budget

end Gnomon
