import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Int.Basic

/-! Interchanges of coloured token leaves on finite rooted unordered trees.
Each depth admits a token or an unordered multiset of subtrees. -/
noncomputable section
open scoped Classical
namespace Exchange

def unitAt {A : Type} (a x : A) : ℤ := if x = a then 1 else 0
def diff {A : Type} (a b : A) (x : A) := unitAt b x - unitAt a x

def fits {C : Type} (i j : C) (v : C → ℤ) :=
  diff i j = v ∨ diff j i = v

structure Space (C : Type) where
  obj : Type
  total : obj → C → ℤ
  move : C → C → obj → obj → Prop
  rule : ∀ {i j a b}, move i j a b → ∀ k, total b k - total a k = diff i j k

variable {C : Type}

def swap (S : Space C) (a b : S.obj) (i j : C) :=
  i ≠ j ∧ ∃ x, S.move i j a x ∧ S.move j i x b

def Two (S : Space C) :=
  ∀ a b : S.obj, a ≠ b → ∃ v w : C → ℤ, ∀ i j, swap S a b i j → fits i j v ∨ fits i j w

def token (C : Type) : Space C where
  obj := C
  total := unitAt
  move i j a b := a = i ∧ b = j
  rule := by rintro i j _ _ ⟨rfl,rfl⟩ k; rfl

theorem token_two (C : Type) : Two (token C) := by
  intro a b ne
  refine ⟨fun _ => 0,fun _ => 0,?_⟩
  rintro i j ⟨_,x,⟨ha,_⟩,⟨_,hb⟩⟩
  exact (ne (ha.trans hb.symm)).elim

def forest (S : Space C) : Space C where
  obj := Multiset S.obj
  total m k := (m.map (fun x => S.total x k)).sum
  move i j u v := ∃ a b r, S.move i j a b ∧ u = a ::ₘ r ∧ v = b ::ₘ r
  rule := by
    rintro i j _ _ ⟨a,b,r,h,rfl,rfl⟩ k
    simp only [Multiset.map_cons,Multiset.sum_cons,add_sub_add_right_eq_sub]
    exact S.rule h k

def hist {A : Type} (u : Multiset A) (x : A) : ℤ := u.count x

lemma hist_step {A : Type} (r : Multiset A) (a b x : A) :
    hist (b ::ₘ r) x - hist (a ::ₘ r) x = diff a b x := by
  simp only [hist,Multiset.count_cons,diff,unitAt]
  split_ifs <;> grind

lemma move_ne {S : Space C} {a b : S.obj} {i j : C} (ne : i ≠ j)
    (h : S.move i j a b) : a ≠ b := by
  intro e
  have z := S.rule h i
  simp [e,diff,unitAt,ne] at z

lemma unpack {S : Space C} {u v : Multiset S.obj} {i j : C}
    (h : swap (forest S) u v i j) :
    ∃ a b c d : S.obj, S.move i j a b ∧ S.move j i c d ∧
      ∀ x, hist v x - hist u x = diff a b x + diff c d x := by
  obtain ⟨_,m,⟨a,b,r,ab,hu,hm⟩,⟨c,d,t,cd,hm',hv⟩⟩ := h
  refine ⟨a,b,c,d,ab,cd,?_⟩
  intro x
  have p : hist m x - hist u x = diff a b x := by rw [hm,hu]; exact hist_step _ _ _ _
  have q : hist v x - hist m x = diff c d x := by rw [hm',hv]; exact hist_step _ _ _ _
  omega

lemma single_diff {A : Type} {a b c d p q : A} (pq : p ≠ q) (ab : a ≠ b) (cd : c ≠ d)
    (eq : ∀ z, diff p q z = diff a b z + diff c d z) :
    (a = p ∧ b = c ∧ d = q) ∨ (c = p ∧ d = a ∧ b = q) := by
  have ha := eq a
  have hc := eq c
  have hb := eq b
  have hd := eq d
  have hp := eq p
  have hq := eq q
  unfold diff unitAt at ha hb hc hd hp hq
  grind (splits := 24)

lemma from_one {S : Space C} {p q : S.obj} (pq : p ≠ q)
    {u v : Multiset S.obj} (eq : ∀ z, hist v z - hist u z = diff p q z)
    {i j : C} (s : swap (forest S) u v i j) : swap S p q i j ∨ swap S p q j i := by
  obtain ⟨a,b,c,d,ab,cd,h⟩ := unpack s
  rcases single_diff pq (move_ne s.1 ab) (move_ne s.1.symm cd)
    (fun z => (eq z).symm.trans (h z)) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact .inl ⟨s.1,_,ab,cd⟩
  · exact .inr ⟨s.1.symm,_,cd,ab⟩

lemma no_chain {A : Type} {a b c d : A} (na : a ≠ d) (nb : b ≠ c) (ab : a ≠ b) (cd : c ≠ d)
    (z : A) :
    ((diff a b z + diff c d z < 0) ↔ z = a ∨ z = c) ∧
    ((0 < diff a b z + diff c d z) ↔ z = b ∨ z = d) := by
  unfold diff unitAt
  grind

theorem forest_two {S : Space C} (prev : Two S) : Two (forest S) := by
  change ∀ u v : Multiset S.obj, u ≠ v → _
  intro u v ne
  by_cases one : ∃ p q : S.obj, ∀ z, hist v z - hist u z = diff p q z
  · obtain ⟨p,q,eq⟩ := one
    have pq : p ≠ q := by
      rintro rfl
      apply ne
      ext z
      have e := eq z
      simp only [diff,sub_self,hist] at e
      omega
    obtain ⟨r,s,h⟩ := prev p q pq
    refine ⟨r,s,?_⟩
    intro i j ij
    rcases from_one pq eq ij with a|a
    · exact h i j a
    · simpa only [fits,or_comm] using h j i a
  have split {i j : C} (ij : swap (forest S) u v i j) :
      ∃ a b c d : S.obj, S.move i j a b ∧ S.move j i c d ∧
        ∀ z, ((hist v z - hist u z < 0) ↔ z = a ∨ z = c) ∧
             ((0 < hist v z - hist u z) ↔ z = b ∨ z = d) := by
    obtain ⟨a,b,c,d,ab,cd,h⟩ := unpack ij
    have ad : a ≠ d := by
      rintro rfl
      apply one
      refine ⟨c,b,?_⟩
      intro z
      rw [h]
      unfold diff
      omega
    have bc : b ≠ c := by
      rintro rfl
      apply one
      refine ⟨a,d,?_⟩
      intro z
      rw [h]
      unfold diff
      omega
    refine ⟨a,b,c,d,ab,cd,fun z => ?_⟩
    rw [h]
    exact no_chain ad bc (move_ne ij.1 ab) (move_ne ij.1.symm cd) z
  by_cases somePair : ∃ i j, swap (forest S) u v i j
  · obtain ⟨i,j,ij⟩ := somePair
    obtain ⟨a,b,c,d,_,_,h⟩ := split ij
    refine ⟨fun k => S.total b k - S.total a k,fun k => S.total d k - S.total a k,?_⟩
    intro l m lm
    obtain ⟨p,q,r,s,pq,rs,g⟩ := split lm
    have neg := (h a).1.mpr (.inl rfl)
    rcases (g a).1.mp neg with rfl|rfl
    · rcases (h q).2.mp ((g q).2.mpr (.inl rfl)) with rfl|rfl
      · exact .inl (.inl (funext fun k => (S.rule pq k).symm))
      · exact .inr (.inl (funext fun k => (S.rule pq k).symm))
    · rcases (h s).2.mp ((g s).2.mpr (.inr rfl)) with rfl|rfl
      · exact .inl (.inr (funext fun k => (S.rule rs k).symm))
      · exact .inr (.inr (funext fun k => (S.rule rs k).symm))
  exact ⟨fun _ => 0,fun _ => 0,fun i j h => (somePair ⟨i,j,h⟩).elim⟩

def either (S T : Space C) : Space C where
  obj := S.obj ⊕ T.obj
  total := Sum.elim S.total T.total
  move i j a b := match a,b with
    | .inl x,.inl y => S.move i j x y
    | .inr x,.inr y => T.move i j x y
    | _,_ => False
  rule := by
    intro i j a b h
    cases a <;> cases b
    · exact S.rule h
    · contradiction
    · contradiction
    · exact T.rule h

theorem either_two {S T : Space C} (l : Two S) (r : Two T) : Two (either S T) := by
  change ∀ a b : S.obj ⊕ T.obj, a ≠ b → _
  rintro (a|a) (b|b) ne
  · obtain ⟨v,w,h⟩ := l a b (fun e => ne (congrArg Sum.inl e))
    refine ⟨v,w,?_⟩
    rintro i j ⟨n,(x|x),p,q⟩
    · exact h i j ⟨n,x,p,q⟩
    · contradiction
  · refine ⟨fun _ => 0,fun _ => 0,?_⟩
    rintro i j ⟨n,(x|x),p,q⟩ <;> contradiction
  · refine ⟨fun _ => 0,fun _ => 0,?_⟩
    rintro i j ⟨n,(x|x),p,q⟩ <;> contradiction
  · obtain ⟨v,w,h⟩ := r a b (fun e => ne (congrArg Sum.inr e))
    refine ⟨v,w,?_⟩
    rintro i j ⟨n,(x|x),p,q⟩
    · contradiction
    · exact h i j ⟨n,x,p,q⟩

def Tree (C : Type) : ℕ → Space C
  | 0 => token C
  | n+1 => either (token C) (forest (Tree C n))

theorem rooted_swap (C : Type) (n : ℕ) : Two (Tree C n) := by
  induction n with
  | zero => exact token_two C
  | succ n ih => exact either_two (token_two C) (forest_two ih)

end Exchange
#print axioms Exchange.rooted_swap
namespace Exchange
variable {C : Type}
def samePair (i j k l : C) := (i=k ∧ j=l) ∨ (i=l ∧ j=k)

lemma dir_unique {i j k l : C} (ij : i ≠ j) (e : diff i j = diff k l) :
    i=k ∧ j=l := by
  have a := congrFun e i
  have b := congrFun e j
  unfold diff unitAt at a b
  grind

lemma identify {i j k l : C} {v : C → ℤ} (ij : i ≠ j)
    (x : fits i j v) (y : fits k l v) : samePair i j k l := by
  rcases x with rfl|rfl <;> rcases y with y|y
  · exact .inl (dir_unique ij y.symm)
  · exact .inr (dir_unique ij y.symm)
  · exact .inr (dir_unique ij.symm y.symm).symm
  · exact .inl (dir_unique ij.symm y.symm).symm

theorem three {n : ℕ} {a b : (Tree C n).obj} (ne : a ≠ b)
    {i j k l p q : C} (s : swap (Tree C n) a b i j)
    (t : swap (Tree C n) a b k l) (u : swap (Tree C n) a b p q) :
    samePair i j k l ∨ samePair i j p q ∨ samePair k l p q := by
  obtain ⟨v,w,h⟩ := rooted_swap C n a b ne
  rcases h _ _ s with x|x <;> rcases h _ _ t with y|y
  · exact .inl (identify s.1 x y)
  · rcases h _ _ u with z|z
    · exact .inr (.inl (identify s.1 x z))
    · exact .inr (.inr (identify t.1 y z))
  · rcases h _ _ u with z|z
    · exact .inr (.inr (identify t.1 y z))
    · exact .inr (.inl (identify s.1 x z))
  · exact .inl (identify s.1 x y)

/-- The three exchanges forced by arms of lengths 1,2,3. -/
theorem arm_triangle {n : ℕ} {a b : (Tree C n).obj} {x y z : C}
    (r : swap (Tree C n) a b x y) (s : swap (Tree C n) a b x z)
    (t : swap (Tree C n) a b y z) : a=b := by
  by_contra ne
  have h := three ne r s t
  have := r.1
  have := s.1
  have := t.1
  unfold samePair at h
  grind

/-- The second pruning uses A,B and B,C₃ and Cq,C(q−1) with q≥4. -/
theorem terminal_pairs {n : ℕ} {a b : (Tree C n).obj} {x y z p q : C}
    (r : swap (Tree C n) a b x y) (s : swap (Tree C n) a b y z)
    (t : swap (Tree C n) a b p q) (xz : x ≠ z) (px : p ≠ x)
    (py : p ≠ y) (pz : p ≠ z) : a=b := by
  by_contra ne
  have h := three ne r s t
  have := r.1
  unfold samePair at h
  grind
end Exchange
#print axioms Exchange.arm_triangle
#print axioms Exchange.terminal_pairs
