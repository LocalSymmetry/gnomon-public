import Init

/-!
Finite simple graphs on explicit vertex and edge carriers.
The only fixed labels are the enumeration used to present each graph.
The isomorphism on vertices may change for every card.
-/
namespace Gnomon

structure Bij (α β : Type) where
  f : α → β
  inv : β → α
  left : ∀ x, inv (f x) = x
  right : ∀ y, f (inv y) = y

structure Graph (n m : Nat) where
  a : Fin m → Fin n
  b : Fin m → Fin n
  ordered : ∀ e, a e < b e
  simple : ∀ i j, a i = a j → b i = b j → i = j

namespace Graph
variable {n m r s : Nat}

def joins (G : Graph n m) (i : Fin m) (x y : Fin n) : Prop :=
  (G.a i = x ∧ G.b i = y) ∨ (G.a i = y ∧ G.b i = x)

def Adj (G : Graph n m) (x y : Fin n) : Prop := ∃ i, G.joins i x y

def Card (G : Graph n m) (e : Fin m) (x y : Fin n) : Prop :=
  ∃ i, i ≠ e ∧ G.joins i x y

def Iso (G : Graph n m) (H : Graph r s) : Prop :=
  ∃ p : Bij (Fin n) (Fin r), ∀ x y, G.Adj x y ↔ H.Adj (p.f x) (p.f y)

/-- Bijection of edge indices preserves multiplicities, even for repeated cards.
Each card isomorphism acts on the entire vertex set, including isolated vertices. -/
def SameDeck (G : Graph n m) (H : Graph r s) : Prop :=
  ∃ f : Bij (Fin m) (Fin s), ∀ e, ∃ p : Bij (Fin n) (Fin r),
    ∀ x y, G.Card e x y ↔ H.Card (f.f e) (p.f x) (p.f y)

/-- No nonconstant binary coloring is constant on both ends of every edge. -/
def Connected (G : Graph n m) : Prop :=
  0 < n ∧ ∀ c : Fin n → Bool, (∀ i, c (G.a i) = c (G.b i)) → ∀ x y, c x = c y

def CardConnected (G : Graph n m) (e : Fin m) : Prop :=
  ∀ c : Fin n → Bool, (∀ i, i ≠ e → c (G.a i) = c (G.b i)) → ∀ x y, c x = c y

def Reconstructible (G : Graph n m) : Prop :=
  ∀ {r s : Nat} (H : Graph r s), G.SameDeck H → G.Iso H

/-- Target proposition. A definition is not a proof of this proposition. -/
def RankThreeERC : Prop := ∀ (n : Nat) (G : Graph n (n+2)), G.Connected → G.Reconstructible

/-- A diagonal cut matrix with k columns requires at least k+1 distinct rows. -/
private theorem rows (G : Graph n m) (v : Fin n)
    (c : Fin m → Fin n → Bool)
    (diag : ∀ i, c i (G.a i) ≠ c i (G.b i))
    (off : ∀ i j, j ≠ i → c i (G.a j) = c i (G.b j))
    (es : List (Fin m)) (nd : es.Nodup) :
    ∃ xs : List (Fin n), xs.length = es.length + 1 ∧ xs.Nodup ∧
      ∀ x ∈ xs, ∀ y ∈ xs, (∀ i ∈ es, c i x = c i y) → x = y := by
  induction es with
  | nil =>
    refine ⟨[v],rfl,by simp,?_⟩
    simp
  | cons e es ih =>
    obtain ⟨ne,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨xs,len,nod,sep⟩ := ih nd'
    have fresh : ∃ a : Fin n, ∀ y ∈ xs, ¬ (∀ i ∈ e::es, c i a = c i y) := by
      by_cases h : ∃ y ∈ xs, ∀ i ∈ e::es, c i (G.a e) = c i y
      · obtain ⟨y,hy,rw1⟩ := h
        refine ⟨G.b e,?_⟩
        intro z hz rw2
        have yz : y = z := by
          apply sep y hy z hz
          intro i hi
          have hi' := List.mem_cons_of_mem e hi
          have hne : e ≠ i := fun eq => ne (eq ▸ hi)
          exact (rw1 i hi').symm.trans ((off i e hne).trans (rw2 i hi'))
        subst z
        exact diag e ((rw1 e (by simp)).trans (rw2 e (by simp)).symm)
      · exact ⟨G.a e, fun y hy eq => h ⟨y,hy,eq⟩⟩
    obtain ⟨a,ha⟩ := fresh
    refine ⟨a::xs,by simp [len], List.nodup_cons.mpr ⟨fun h => ha a h (fun _ _ => rfl),nod⟩,?_⟩
    intro x hx y hy eq
    rcases List.mem_cons.mp hx with ha' | hx'
    · subst x
      rcases List.mem_cons.mp hy with heq | hy'
      · exact heq.symm
      · exact False.elim (ha y hy' eq)
    · rcases List.mem_cons.mp hy with heq | hy'
      · subst y
        exact False.elim (ha x hx' (fun i hi => (eq i hi).symm))
      · exact sep x hx' y hy' (fun i hi => eq i (List.mem_cons_of_mem e hi))

theorem connected_card_exists (G : Graph n m) (hc : G.Connected) (hm : n ≤ m) :
    ∃ e, G.CardConnected e := by
  classical
  apply Classical.byContradiction
  intro none
  have split : ∀ e : Fin m, ∃ c : Fin n → Bool, c (G.a e) ≠ c (G.b e) ∧
      ∀ j, j ≠ e → c (G.a j) = c (G.b j) := by
    intro e
    apply Classical.byContradiction
    intro no
    apply none
    refine ⟨e,?_⟩
    intro c good
    apply hc.2 c
    intro i
    by_cases h : i = e
    · subst i
      exact Classical.byContradiction fun bad => no ⟨c,bad,good⟩
    · exact good i h
  let c i := Classical.choose (split i)
  obtain ⟨xs,len,nod,_⟩ := rows G ⟨0,hc.1⟩ c
    (fun i => (Classical.choose_spec (split i)).1)
    (fun i => (Classical.choose_spec (split i)).2) (List.finRange m) (List.nodup_finRange m)
  have bound := nod.length_le_of_subset (l₂ := List.finRange n) (fun {x} _ => List.mem_finRange x)
  rw [List.length_finRange] at len bound
  omega

theorem connected_rival {G : Graph n m} {H : Graph r s}
    (hc : G.Connected) (hm : n ≤ m) (hd : G.SameDeck H) : H.Connected := by
  obtain ⟨e,he⟩ := G.connected_card_exists hc hm
  obtain ⟨f,hf⟩ := hd
  obtain ⟨p,hp⟩ := hf e
  refine ⟨Nat.zero_lt_of_lt (p.f ⟨0,hc.1⟩).isLt,?_⟩
  intro c good x y
  have lift : ∀ i, i ≠ e → c (p.f (G.a i)) = c (p.f (G.b i)) := by
    intro i hi
    obtain ⟨j,_,hj⟩ := (hp _ _).mp ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩
    rcases hj with ⟨a,b⟩ | ⟨a,b⟩
    · rw [←a,←b]; exact good j
    · rw [←a,←b]; exact (good j).symm
  have out := he (fun z => c (p.f z)) lift (p.inv x) (p.inv y)
  simpa only [p.right] using out

theorem restricted_iff :
    RankThreeERC ↔ ∀ (n : Nat) (G : Graph n (n+2)), G.Connected →
      ∀ {r s : Nat} (H : Graph r s), H.Connected → G.SameDeck H → G.Iso H := by
  constructor
  · intro ht n G hc r s H _ hd
    exact ht n G hc H hd
  · intro ht n G hc r s H hd
    exact ht n G hc H (connected_rival hc (by omega) hd) hd

#print axioms connected_card_exists
#print axioms connected_rival
#print axioms restricted_iff
end Graph
end Gnomon

namespace Gnomon
namespace Graph

private theorem mapNodup {α β : Type} (f : α → β) (hf : Function.Injective f)
    (xs : List α) (hn : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hxs⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih hxs⟩
    intro h
    obtain ⟨b,hb,he⟩ := List.mem_map.mp h
    exact ha ((hf he) ▸ hb)

theorem fin_bound {n m} (f : Fin n → Fin m) (hf : Function.Injective f) : n ≤ m := by
  have nod := mapNodup f hf _ (List.nodup_finRange n)
  have bound := nod.length_le_of_subset (l₂ := List.finRange m) (fun {x} _ => List.mem_finRange x)
  simpa using bound

theorem bij_size {n m} (p : Bij (Fin n) (Fin m)) : n = m := by
  apply Nat.le_antisymm
  · apply fin_bound p.f
    intro x y h
    simpa only [p.left] using congrArg p.inv h
  · apply fin_bound p.inv
    intro x y h
    simpa only [p.right] using congrArg p.f h

theorem same_sizes {n m r s} {G : Graph n m} {H : Graph r s}
    (hm : 0 < m) (hd : G.SameDeck H) : n = r ∧ m = s := by
  obtain ⟨f,hf⟩ := hd
  obtain ⟨p,_⟩ := hf ⟨0,hm⟩
  exact ⟨bij_size p,bij_size f⟩

private def code (a b : Nat) := if b = 1 then 0 else if b = 2 then 1+a else 3+a

private theorem codeInj {a b x y n : Nat} (hn : n ≤ 4)
    (h : a < b) (h' : b < n) (k : x < y) (k' : y < n)
    (eq : code a b = code x y) : a = x ∧ b = y := by
  unfold code at eq
  split at eq <;> split at eq <;> try split at eq
  all_goals try split at eq
  all_goals omega

private def encode {n} (hn : n ≤ 4) (a b : Fin n) (h : a < b) : Fin (n+2) :=
  ⟨code a.val b.val, by
    unfold code
    split <;> try split
    all_goals omega⟩

private theorem complete4 {n} (G : Graph n (n+2)) (hn : n ≤ 4)
    (x y : Fin n) (h : x < y) : ∃ i, G.a i = x ∧ G.b i = y := by
  let f := fun i => encode hn (G.a i) (G.b i) (G.ordered i)
  have inj : Function.Injective f := by
    intro i j eq
    obtain ⟨a,b⟩ := codeInj hn (G.ordered i) (G.b i).isLt (G.ordered j) (G.b j).isLt
      (congrArg Fin.val eq)
    exact G.simple i j (Fin.ext a) (Fin.ext b)
  let xs := (List.finRange (n+2)).map f
  have nod : xs.Nodup := mapNodup f inj _ (List.nodup_finRange _)
  let v := encode hn x y h
  have mem : v ∈ xs := by
    apply Classical.byContradiction
    intro hv
    have nod' := List.nodup_cons.mpr ⟨hv,nod⟩
    have l := nod'.length_le_of_subset (l₂ := List.finRange (n+2))
      (fun {z} _ => List.mem_finRange z)
    simp [xs] at l
  obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
  obtain ⟨u,v'⟩ := codeInj hn (G.ordered i) (G.b i).isLt h y.isLt (congrArg Fin.val eq)
  exact ⟨i,Fin.ext u,Fin.ext v'⟩

theorem rankThree_small {n} (G : Graph n (n+2)) (hn : n ≤ 4) : G.Reconstructible := by
  intro r s H hd
  obtain ⟨eqn, eqm⟩ := same_sizes (by omega) hd
  subst r
  subst s
  refine ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩,fun x y => ?_⟩
  change G.Adj x y ↔ H.Adj x y
  have transfer (A B : Graph n (n+2)) (hx : A.Adj x y) : B.Adj x y := by
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := complete4 B hn (A.a i) (A.b i) (A.ordered i)
    refine ⟨j,?_⟩
    unfold joins at hi ⊢
    rwa [hj.1,hj.2]
  exact ⟨transfer G H,transfer H G⟩

def K4 : Graph 4 6 where
  a i := if i = 2 ∨ i = 4 then 1 else if i = 5 then 2 else 0
  b i := if i = 0 then 1 else if i.val < 3 then 2 else 3
  ordered := by decide
  simple := by decide

theorem K4_connected : K4.Connected := by
  refine ⟨by decide,?_⟩
  intro c h x y
  have all (z : Fin 4) : c z = c 0 := by
    by_cases he : z = 0
    · rw [he]
    obtain ⟨i,hi,hj⟩ := complete4 K4 (by decide) 0 z (by omega)
    have eq := h i
    rwa [hi,hj,eq_comm] at eq
  exact (all x).trans (all y).symm

theorem K4_reconstructible : K4.Reconstructible := rankThree_small _ (by decide)

theorem target_negation :
    (¬ RankThreeERC) ↔ ∃ (n : Nat) (G : Graph n (n+2)),
        G.Connected ∧ ∃ (r s : Nat) (H : Graph r s), G.SameDeck H ∧ ¬ G.Iso H := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    apply h
    intro n G hc r s H hd
    exact Classical.byContradiction (fun ni => bad ⟨n,G,hc,r,s,H,hd,ni⟩)
  · rintro ⟨n,G,hc,r,s,H,hd,ni⟩ ht
    exact ni (ht n G hc H hd)

#print axioms same_sizes
#print axioms rankThree_small
#print axioms K4_connected
#print axioms K4_reconstructible
#print axioms target_negation
end Graph
end Gnomon

namespace Gnomon.Graph
namespace Counting
variable {α β : Type} {n m : Nat}

def sum (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem add (xs : List α) (f h : α → Nat) :
    sum xs (fun x => f x + h x) = sum xs f + sum xs h := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [sum, List.map_cons, List.sum_cons] at *
    omega

theorem mul (xs : List α) (f : α → Nat) (k : Nat) :
    sum xs (fun x => k * f x) = k * sum xs f := by
  induction xs with
  | nil => simp [sum]
  | cons a xs ih =>
    simp only [sum, List.map_cons, List.sum_cons, Nat.mul_add] at *
    rw [ih]

theorem constant (xs : List α) (k : Nat) :
    sum xs (fun _ => k) = xs.length * k := by
  induction xs with
  | nil => simp [sum]
  | cons a xs ih =>
    simp only [sum, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

theorem exchange (xs : List α) (ys : List β) (f : α → β → Nat) :
    sum xs (fun x => sum ys (f x)) = sum ys (fun y => sum xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = sum ys (fun _ => 0)
    rw [constant, Nat.mul_zero]
  | cons a xs ih =>
    change sum ys (f a) + sum xs (fun x => sum ys (f x)) =
      sum ys (fun y => f a y + sum xs (fun x => f x y))
    rw [ih,add]

theorem reorder {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons a p ih => simp [ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem reindex (xs : List α) (nd : xs.Nodup) (all : ∀ x, x ∈ xs)
    (p : Bij α α) (f h : α → Nat) (eq : ∀ x, f x = h (p.f x)) :
    sum xs f = sum xs h := by
  have inj : Function.Injective p.f := by
    intro a b e
    simpa only [p.left] using congrArg p.inv e
  have perm := (List.perm_ext_iff_of_nodup (mapNodup p.f inj xs nd) nd).mpr
    (fun a => ⟨fun _ => all a, fun _ => List.mem_map.mpr ⟨p.inv a,all _,p.right _⟩⟩)
  have mp : xs.map f = (xs.map p.f).map h := by
    rw [List.map_map]
    exact List.map_inj_left.mpr fun x _ => eq x
  unfold sum
  rw [mp]
  exact reorder (perm.map h)

abbrev Mask (m : Nat) := Fin m → Bool

def masks : (m : Nat) → List (Mask m)
  | 0 => [fun _ => false]
  | m+1 => (masks m).map (fun f => Fin.cases (motive := fun _ => Bool) false f) ++
           (masks m).map (fun f => Fin.cases (motive := fun _ => Bool) true f)

theorem masks_all (f : Mask m) : f ∈ masks m := by
  induction m with
  | zero =>
    have e : f = fun _ => false := funext fun i => Fin.elim0 i
    simp [masks,e]
  | succ m ih =>
    rw [masks, List.mem_append, List.mem_map, List.mem_map]
    let t : Mask m := fun i => f i.succ
    have eq : Fin.cases (motive := fun _ => Bool) (f 0) t = f := by
      funext x
      cases x using Fin.cases <;> simp [t]
    cases e : f 0 with
    | false => exact .inl ⟨t,ih t,by rw [e] at eq; exact eq⟩
    | true => exact .inr ⟨t,ih t,by rw [e] at eq; exact eq⟩

theorem masks_nd (m : Nat) : (masks m).Nodup := by
  induction m with
  | zero => simp [masks]
  | succ m ih =>
    have inj (b : Bool) : Function.Injective
        (fun f : Mask m => Fin.cases (motive := fun _ => Bool) b f) := by
      intro f h eq
      funext i
      simpa using congrFun eq i.succ
    rw [masks, List.nodup_append]
    refine ⟨mapNodup _ (inj _) _ ih,mapNodup _ (inj _) _ ih,?_⟩
    intro a ha b hb eq
    obtain ⟨s,_,hs⟩ := List.mem_map.mp ha
    obtain ⟨t,_,ht⟩ := List.mem_map.mp hb
    have bad := congrFun (hs.trans (eq.trans ht.symm)) 0
    simp at bad

def permute (p : Bij (Fin m) (Fin m)) : Bij (Mask m) (Mask m) where
  f x i := x (p.inv i)
  inv y i := y (p.f i)
  left x := funext fun i => congrArg x (p.left i)
  right y := funext fun i => congrArg y (p.right i)

def weight (x : Mask m) := sum (List.finRange m) (fun i => if x i then 1 else 0)

theorem wt (p : Bij (Fin m) (Fin m)) (x : Mask m) : weight x = weight ((permute p).f x) := by
  apply reindex _ (List.nodup_finRange _) List.mem_finRange p
  intro i
  simp [permute,p.left]

theorem unchosen (x : Mask m) :
    sum (List.finRange m) (fun i => if x i then 0 else 1) = m - weight x := by
  have eq : sum (List.finRange m) (fun i => if x i then 0 else 1) + weight x = m := by
    unfold weight
    rw [← add]
    have h : (fun i => (if x i then 0 else 1) + (if x i then 1 else 0)) = (fun _ => 1) := by
      funext i
      cases x i <;> rfl
    rw [h,constant,List.length_finRange,Nat.mul_one]
  omega
end Counting
end Gnomon.Graph
namespace Gnomon.Graph.Counting
variable {n m : Nat}

def symmetric (p : Bij (Fin n) (Fin n)) : Bij (Fin n) (Fin n) :=
  ⟨p.inv, p.f, p.right, p.left⟩

theorem unique_edge (G : Graph n m) (i j : Fin m)
    (eq : ∀ a b, G.joins i a b ↔ G.joins j a b) : i = j := by
  have h := (eq _ _).mp (Or.inl ⟨rfl,rfl⟩)
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · exact G.simple i j a.symm b.symm
  · have bad := G.ordered j
    rw [a,b] at bad
    exact False.elim ((Nat.lt_asymm (G.ordered i)) bad)

theorem matchEdge (G H : Graph n m) (e d : Fin m) (p : Bij (Fin n) (Fin n))
    (matchCard : ∀ x y, G.Card e x y ↔ H.Card d (p.f x) (p.f y)) :
    ∃ f : Fin m → Fin m, f e = d ∧ ∀ i, i ≠ e → f i ≠ d ∧
       ∀ x y, G.joins i x y ↔ H.joins (f i) (p.f x) (p.f y) := by
  have inj (a b : Fin n) (h : p.f a = p.f b) : a = b := by
    simpa only [p.left] using congrArg p.inv h
  have pick (i : Fin m) : ∃ j : Fin m, (i = e → j = d) ∧ (i ≠ e → j ≠ d ∧
      ∀ x y, G.joins i x y ↔ H.joins j (p.f x) (p.f y)) := by
    by_cases h : i = e
    · exact ⟨d, fun _ => rfl, fun hn => False.elim (hn h)⟩
    obtain ⟨j,ne,edge⟩ := (matchCard _ _).mp ⟨i,h,Or.inl ⟨rfl,rfl⟩⟩
    refine ⟨j, fun t => False.elim (h t), fun _ => ⟨ne,?_⟩⟩
    intro x y
    have lift (a b) : p.f a = p.f b ↔ a = b := ⟨inj _ _, congrArg p.f⟩
    rcases edge with ⟨a,b⟩ | ⟨a,b⟩
    · simp only [joins,a,b,lift]
    · simp only [joins,a,b,lift]
      rw [or_comm, @and_comm (G.a i = y), @and_comm (G.a i = x)]
  exact ⟨fun i => Classical.choose (pick i), (Classical.choose_spec (pick e)).1 rfl,
    fun i => (Classical.choose_spec (pick i)).2⟩

theorem pairInverse (G H : Graph n m) (e d : Fin m) (p : Bij (Fin n) (Fin n))
    (f t : Fin m → Fin m)
    (f0 : f e = d) (t0 : t d = e)
    (hf : ∀ i, i ≠ e → f i ≠ d ∧ ∀ x y, G.joins i x y ↔ H.joins (f i) (p.f x) (p.f y))
    (ht : ∀ j, j ≠ d → t j ≠ e ∧ ∀ x y, H.joins j x y ↔ G.joins (t j) (p.inv x) (p.inv y)) :
    ∀ i, t (f i) = i := by
  intro i
  by_cases he : i = e
  · rw [he,f0,t0]
  symm
  apply unique_edge
  intro a b
  have h := ((hf i he).2 a b).trans ((ht _ (hf i he).1).2 _ _)
  simpa only [p.left] using h

theorem edges (G H : Graph n m) (e d : Fin m) (p : Bij (Fin n) (Fin n))
    (h : ∀ x y, G.Card e x y ↔ H.Card d (p.f x) (p.f y)) :
    ∃ r : Bij (Fin m) (Fin m), r.f e = d ∧ ∀ i, i ≠ e →
       ∀ x y, G.joins i x y ↔ H.joins (r.f i) (p.f x) (p.f y) := by
  obtain ⟨f,f0,hf⟩ := matchEdge G H e d p h
  obtain ⟨t,t0,ht⟩ := matchEdge H G d e (symmetric p) (fun a b => by
    simpa only [symmetric,p.right] using (h (p.inv a) (p.inv b)).symm)
  exact ⟨⟨f,t,pairInverse G H e d p f t f0 t0 hf ht,
                pairInverse H G d e (symmetric p) t f t0 f0 ht hf⟩,
          f0,fun i hi => (hf i hi).2⟩

def sub (G : Graph n m) (s : Mask m) (x y : Fin n) : Prop :=
  ∃ i, s i = true ∧ G.joins i x y

theorem sub_transport (G H : Graph n m) (e : Fin m) (p : Bij (Fin n) (Fin n))
    (r : Bij (Fin m) (Fin m))
    (he : ∀ i, i ≠ e → ∀ x y, G.joins i x y ↔ H.joins (r.f i) (p.f x) (p.f y))
    (s : Mask m) (omitted : s e = false) (x y : Fin n) :
    sub G s x y ↔ sub H ((permute r).f s) (p.f x) (p.f y) := by
  have avoid (i) (h : s i = true) : i ≠ e := by
    intro bad
    simp [bad,omitted] at h
  constructor
  · rintro ⟨i,hi,hel⟩
    exact ⟨r.f i,by simp [permute,r.left,hi],(he i (avoid i hi) x y).mp hel⟩
  · rintro ⟨j,hj,hel⟩
    refine ⟨r.inv j,hj,(he _ (avoid _ hj) _ _).mpr ?_⟩
    simpa only [r.right] using hel
end Gnomon.Graph.Counting
namespace Gnomon.Graph.Counting
variable {n m : Nat}

abbrev Test (n : Nat) := (Fin n → Fin n → Prop) → Prop

def Invariant (P : Test n) : Prop :=
  ∀ (A B : Fin n → Fin n → Prop) (p : Bij (Fin n) (Fin n)),
    (∀ x y, A x y ↔ B (p.f x) (p.f y)) → (P A ↔ P B)

open Classical in
noncomputable def hit (G : Graph n m) (P : Test n) (k : Nat) (s : Mask m) : Nat :=
  if weight s = k ∧ P (sub G s) then 1 else 0

noncomputable def count (G : Graph n m) (P : Test n) (k : Nat) : Nat :=
  sum (masks m) (hit G P k)

noncomputable def onCard (G : Graph n m) (P : Test n) (k : Nat) (e : Fin m) : Nat :=
  sum (masks m) (fun s => if s e then 0 else hit G P k s)

theorem card_match (G H : Graph n m) (e d : Fin m) (p : Bij (Fin n) (Fin n))
    (h : ∀ x y, G.Card e x y ↔ H.Card d (p.f x) (p.f y))
    (P : Test n) (hi : Invariant P) (k : Nat) :
    onCard G P k e = onCard H P k d := by
  obtain ⟨r,r0,he⟩ := edges G H e d p h
  apply reindex _ (masks_nd m) masks_all (permute r)
  intro s
  have dr : (permute r).f s d = s e := by simp [permute,← r0,r.left]
  rw [dr]
  cases hh : s e with
  | true => rfl
  | false =>
    have hp := hi _ _ p (sub_transport G H e p r he s hh)
    have test : (weight s = k ∧ P (sub G s)) ↔
        (weight ((permute r).f s) = k ∧ P (sub H ((permute r).f s))) := by
      rw [wt r s, hp]
    by_cases b : weight s = k ∧ P (sub G s)
    · have h₁ : hit G P k s = 1 := if_pos b
      have h₂ : hit H P k ((permute r).f s) = 1 := if_pos (test.mp b)
      rw [h₁,h₂]
    · have h₁ : hit G P k s = 0 := if_neg b
      have h₂ : hit H P k ((permute r).f s) = 0 := if_neg (fun e => b (test.mpr e))
      rw [h₁,h₂]

theorem card_sum (G : Graph n m) (P : Test n) (k : Nat) :
    sum (List.finRange m) (onCard G P k) = (m - k) * count G P k := by
  unfold onCard count
  rw [exchange (List.finRange m) (masks m)
    (fun e s => if s e then 0 else hit G P k s), ← mul]
  unfold sum
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro s _
  change sum (List.finRange m) (fun e => if s e then 0 else hit G P k s) =
    (m - k) * hit G P k s
  by_cases yes : weight s = k ∧ P (sub G s)
  · rw [show hit G P k s = 1 from if_pos yes,Nat.mul_one,unchosen,yes.1]
  · rw [show hit G P k s = 0 from if_neg yes]
    simp [constant]

/-- Every invariant test on spanning subgraphs has the same count on
equal decks, for every proper edge weight. Each mask is counted once. -/
theorem proper_count (G H : Graph n m) (hd : G.SameDeck H)
    (P : Test n) (hi : Invariant P) (k : Nat) (hk : k < m) :
    count G P k = count H P k := by
  apply Nat.eq_of_mul_eq_mul_left (n := m - k) (by omega)
  rw [← card_sum, ← card_sum]
  obtain ⟨f,hf⟩ := hd
  apply reindex _ (List.nodup_finRange m) List.mem_finRange f
  intro e
  obtain ⟨p,hp⟩ := hf e
  exact card_match G H e (f.f e) p hp P hi k

#print axioms card_match
#print axioms card_sum
#print axioms proper_count
end Gnomon.Graph.Counting
namespace Gnomon.Graph.Counting
variable {n m k : Nat}

def shape (F : Graph n k) : Test n := fun A =>
  ∃ p : Bij (Fin n) (Fin n), ∀ x y, F.Adj x y ↔ A (p.f x) (p.f y)

theorem shape_invariant (F : Graph n k) : Invariant (shape F) := by
  have forwards (A B : Fin n → Fin n → Prop) (p : Bij (Fin n) (Fin n))
      (h : ∀ x y, A x y ↔ B (p.f x) (p.f y)) (hyp : shape F A) : shape F B := by
    obtain ⟨q,hq⟩ := hyp
    refine ⟨⟨fun x => p.f (q.f x),fun y => q.inv (p.inv y),?_,?_⟩,
      fun x y => (hq _ _).trans (h _ _)⟩
    · intro x
      simp [p.left,q.left]
    · intro y
      simp [p.right,q.right]
  intro A B p h
  exact ⟨forwards A B p h,forwards B A (symmetric p) (fun a b => by
    simpa only [symmetric,p.right] using (h (p.inv a) (p.inv b)).symm)⟩

/-- Pad the test shape with isolated vertices to the common order.
This is an edge-subset count, with no automorphism factor. -/
theorem proper_shape (G H : Graph n m) (hd : G.SameDeck H)
    (F : Graph n k) (hk : k < m) : count G (shape F) k = count H (shape F) k :=
  proper_count G H hd _ (shape_invariant F) k hk

#print axioms proper_shape
end Gnomon.Graph.Counting
