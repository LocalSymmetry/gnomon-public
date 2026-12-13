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
