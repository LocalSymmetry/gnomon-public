import Std
/- Finite lower witness and six-mask exclusion, kernel-checked via decide
   and omega. The external algebraic input is the degree-three root bound. -/
namespace Witness
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def data : List (Nat × Nat) :=
  [(1,0), (28,0), (8,0), (30,95), (64,40), (46,0), (27,88), (77,3), (22,0), (34,7), (79,25), (78,34), (50,62), (42,19), (12,0), (45,0), (96,0), (69,27), (89,0), (67,0), (33,0), (51,77), (70,74), (20,19), (75,14), (63,71), (18,0), (19,95), (47,39), (55,85), (85,73), (52,36)]

def polys : List (Nat × Nat × Nat × Nat) :=
  [(0,0,0,0),(1,60,66,67),(74,96,34,6),(58,75,28,11),(9,22,63,21)]

def value (q : Nat × Nat × Nat × Nat) (x : Nat) : Nat :=
  let (a,b,c,d) := q
  (((a*x+b)*x+c)*x+d)%97

def words := polys.map (fun q => data.map (fun xy => value q xy.1))
def count (q : Nat × Nat × Nat × Nat) :=
  (data.filter (fun xy => value q xy.1 == xy.2)).length

theorem domain :
    data.length = 32 ∧ (data.map Prod.fst).Nodup ∧
    data.all (fun xy => xy.1 < 97 && xy.2 < 97 && xy.1^32 % 97 == 1) = true := by
  decide +kernel

theorem checkFive : words.Nodup ∧ polys.map count = [12,12,12,12,12] := by
  decide +kernel

variable {α : Type}

def tally : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, g => g x + tally xs g

def hits (xs : List α) (a : α → Bool) :=
  tally xs fun x => (a x).toNat

def pair (xs : List α) (a b : α → Bool) :=
  tally xs fun x => (a x && b x).toNat

theorem row (a b c d e f : Bool) :
    2 * (a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat) ≤
      3 + (a && b).toNat + (a && c).toNat + (a && d).toNat + (a && e).toNat + (a && f).toNat + (b && c).toNat + (b && d).toNat + (b && e).toNat + (b && f).toNat + (c && d).toNat + (c && e).toNat + (c && f).toNat + (d && e).toNat + (d && f).toNat + (e && f).toNat := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

variable (xs : List α) (a b c d e f : α → Bool)

theorem bound :
    2 * (hits xs a + hits xs b + hits xs c + hits xs d + hits xs e + hits xs f) ≤
    3 * xs.length + pair xs a b + pair xs a c + pair xs a d + pair xs a e + pair xs a f + pair xs b c + pair xs b d + pair xs b e + pair xs b f + pair xs c d + pair xs c e + pair xs c f + pair xs d e + pair xs d f + pair xs e f := by
  induction xs with
  | nil => simp [hits, pair, tally]
  | cons x xs ih =>
    have hr := row (a x) (b x) (c x) (d x) (e x) (f x)
    simp only [hits, pair, tally, List.length_cons] at ih ⊢
    omega

theorem noSix (n : xs.length = 32)
    (low : 12 ≤ hits xs a ∧ 12 ≤ hits xs b ∧ 12 ≤ hits xs c ∧ 12 ≤ hits xs d ∧ 12 ≤ hits xs e ∧ 12 ≤ hits xs f)
    (high : pair xs a b ≤ 3 ∧
     pair xs a c ≤ 3 ∧
     pair xs a d ≤ 3 ∧
     pair xs a e ≤ 3 ∧
     pair xs a f ≤ 3 ∧
     pair xs b c ≤ 3 ∧
     pair xs b d ≤ 3 ∧
     pair xs b e ≤ 3 ∧
     pair xs b f ≤ 3 ∧
     pair xs c d ≤ 3 ∧
     pair xs c e ≤ 3 ∧
     pair xs c f ≤ 3 ∧
     pair xs d e ≤ 3 ∧
     pair xs d f ≤ 3 ∧
     pair xs e f ≤ 3) : False := by
  have h := bound xs a b c d e f
  omega

#print axioms domain
#print axioms checkFive
#print axioms noSix
end Witness
