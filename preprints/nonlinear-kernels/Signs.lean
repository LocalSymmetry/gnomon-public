import Std

/-! Systematic one-error recovery for a single signed mode on twelve signs.
Bit zero of the message is c and bits 1 to 12 are the membership bits.
Bit i of a word is the reading at query i, least significant first. -/

namespace Gnomon.Signs

abbrev Word := BitVec 18
abbrev Message := Fin 13 → Bool

def pick {n : Nat} (b : Bool) (x : BitVec n) : BitVec n := if b then x else 0

def encode (x : Message) : Word :=
  pick (x 0) 262143#18 ^^^
  pick (x 1) 25#18 ^^^
  pick (x 2) 42#18 ^^^
  pick (x 3) 75#18 ^^^
  pick (x 4) 385#18 ^^^
  pick (x 5) 642#18 ^^^
  pick (x 6) 1155#18 ^^^
  pick (x 7) 2184#18 ^^^
  pick (x 8) 4233#18 ^^^
  pick (x 9) 8330#18 ^^^
  pick (x 10) 49153#18 ^^^
  pick (x 11) 81922#18 ^^^
  pick (x 12) 147592#18

def syndrome (w : Word) : BitVec 5 :=
  pick (w.getLsbD 0) 1#5 ^^^
  pick (w.getLsbD 1) 2#5 ^^^
  pick (w.getLsbD 2) 3#5 ^^^
  pick (w.getLsbD 3) 4#5 ^^^
  pick (w.getLsbD 4) 5#5 ^^^
  pick (w.getLsbD 5) 6#5 ^^^
  pick (w.getLsbD 6) 7#5 ^^^
  pick (w.getLsbD 7) 8#5 ^^^
  pick (w.getLsbD 8) 9#5 ^^^
  pick (w.getLsbD 9) 10#5 ^^^
  pick (w.getLsbD 10) 11#5 ^^^
  pick (w.getLsbD 11) 12#5 ^^^
  pick (w.getLsbD 12) 13#5 ^^^
  pick (w.getLsbD 13) 14#5 ^^^
  pick (w.getLsbD 14) 16#5 ^^^
  pick (w.getLsbD 15) 17#5 ^^^
  pick (w.getLsbD 16) 18#5 ^^^
  pick (w.getLsbD 17) 28#5

theorem pick_add (b c : Bool) (x : BitVec 5) :
    pick (b ^^ c) x = pick b x ^^^ pick c x := by
  cases b <;> cases c <;> simp [pick]

theorem linear (a b : Word) :
    syndrome (a ^^^ b) = syndrome a ^^^ syndrome b := by
  simp only [syndrome,BitVec.getLsbD_xor,pick_add]
  ac_rfl

theorem good (b : Bool) (w : Word) (h : syndrome w = 0#5) :
    syndrome (pick b w) = 0#5 := by
  cases b
  · change syndrome 0#18 = 0#5
    decide
  exact h

theorem valid (x : Message) : syndrome (encode x) = 0#5 := by
  simp only [encode,linear]
  rw [good (x 0) 262143#18 (by decide)]
  rw [good (x 1) 25#18 (by decide)]
  rw [good (x 2) 42#18 (by decide)]
  rw [good (x 3) 75#18 (by decide)]
  rw [good (x 4) 385#18 (by decide)]
  rw [good (x 5) 642#18 (by decide)]
  rw [good (x 6) 1155#18 (by decide)]
  rw [good (x 7) 2184#18 (by decide)]
  rw [good (x 8) 4233#18 (by decide)]
  rw [good (x 9) 8330#18 (by decide)]
  rw [good (x 10) 49153#18 (by decide)]
  rw [good (x 11) 81922#18 (by decide)]
  rw [good (x 12) 147592#18 (by decide)]
  decide

/-- Index 18 is the no-error case, since shifting clears the word. -/
def errorWord (i : Fin 19) : Word := 1#18 <<< i.val

def locate (s : BitVec 5) : Word :=
  match s.toNat with
  | 1 => 1#18
  | 2 => 2#18
  | 3 => 4#18
  | 4 => 8#18
  | 5 => 16#18
  | 6 => 32#18
  | 7 => 64#18
  | 8 => 128#18
  | 9 => 256#18
  | 10 => 512#18
  | 11 => 1024#18
  | 12 => 2048#18
  | 13 => 4096#18
  | 14 => 8192#18
  | 16 => 16384#18
  | 17 => 32768#18
  | 18 => 65536#18
  | 28 => 131072#18
  | _ => 0

theorem lookup : ∀ i : Fin 19, locate (syndrome (errorWord i)) = errorWord i := by
  decide

def correct (w : Word) := w ^^^ locate (syndrome w)

theorem recover (x : Message) (i : Fin 19) :
    correct (encode x ^^^ errorWord i) = encode x := by
  rw [correct,linear,valid,BitVec.zero_xor,lookup,BitVec.xor_assoc,
      BitVec.xor_self,BitVec.xor_zero]

def read (w : Word) (j : Fin 13) : Bool :=
  match j.val with
  | 0 => w.getLsbD 2
  | 1 => w.getLsbD 2 ^^ w.getLsbD 4
  | 2 => w.getLsbD 2 ^^ w.getLsbD 5
  | 3 => w.getLsbD 2 ^^ w.getLsbD 6
  | 4 => w.getLsbD 2 ^^ w.getLsbD 8
  | 5 => w.getLsbD 2 ^^ w.getLsbD 9
  | 6 => w.getLsbD 2 ^^ w.getLsbD 10
  | 7 => w.getLsbD 2 ^^ w.getLsbD 11
  | 8 => w.getLsbD 2 ^^ w.getLsbD 12
  | 9 => w.getLsbD 2 ^^ w.getLsbD 13
  | 10 => w.getLsbD 2 ^^ w.getLsbD 15
  | 11 => w.getLsbD 2 ^^ w.getLsbD 16
  | 12 => w.getLsbD 2 ^^ w.getLsbD 17
  | _ => false

theorem pick_bit (b : Bool) (w : Word) (i : Nat) :
    (pick b w).getLsbD i = (b && w.getLsbD i) := by
  cases b <;> simp [pick]

theorem systematic (x : Message) : read (encode x) = x := by
  funext j
  match j with
  | ⟨0,_⟩ => simp only [read,encode,BitVec.getLsbD_xor,pick_bit] <;> simp +ground
  | ⟨1,_⟩ => simp only [read,encode,BitVec.getLsbD_xor,pick_bit] <;> simp +ground
  | ⟨2,_⟩ => simp only [read,encode,BitVec.getLsbD_xor,pick_bit] <;> simp +ground
  | ⟨3,_⟩ => simp only [read,encode,BitVec.getLsbD_xor,pick_bit] <;> simp +ground
  | ⟨4,_⟩ => simp only [read,encode,BitVec.getLsbD_xor,pick_bit] <;> simp +ground
  | ⟨5,_⟩ => simp only [read,encode,BitVec.getLsbD_xor,pick_bit] <;> simp +ground
  | ⟨6,_⟩ => simp only [read,encode,BitVec.getLsbD_xor,pick_bit] <;> simp +ground
  | ⟨7,_⟩ => simp only [read,encode,BitVec.getLsbD_xor,pick_bit] <;> simp +ground
  | ⟨8,_⟩ => simp only [read,encode,BitVec.getLsbD_xor,pick_bit] <;> simp +ground
  | ⟨9,_⟩ => simp only [read,encode,BitVec.getLsbD_xor,pick_bit] <;> simp +ground
  | ⟨10,_⟩ => simp only [read,encode,BitVec.getLsbD_xor,pick_bit] <;> simp +ground
  | ⟨11,_⟩ => simp only [read,encode,BitVec.getLsbD_xor,pick_bit] <;> simp +ground
  | ⟨12,_⟩ => simp only [read,encode,BitVec.getLsbD_xor,pick_bit] <;> simp +ground

theorem decode (x : Message) (i : Fin 19) :
    read (correct (encode x ^^^ errorWord i)) = x := by
  rw [recover,systematic]

theorem unique (x y : Message) (i j : Fin 19)
    (h : encode x ^^^ errorWord i = encode y ^^^ errorWord j) : x = y := by
  rw [← decode x i,h,decode]

/-- The rows of this linear encoder give the exact query masks in the paper.
The constant sign has its own all-ones column. -/
def queries : List (BitVec 12) :=
  [685, 1334, 0, 2503, 1, 2, 4, 2552, 8,
   16, 32, 64, 128, 256, 3584, 512, 1024, 2048]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem query_columns : ∀ i : Fin 13, ∀ q : Fin 18,
    (encode (fun j => decide (j = i))).getLsbD q.val =
      (if i.val = 0 then true else (queries.getD q.val 0).getLsbD (i.val-1)) := by
  decide

/-- Numerical part of the sphere-packing lower bound for 8192 messages. -/
theorem length_bound : ∀ m : Fin 18, 2 ^ m.val < 8192 * (m.val + 1) := by
  decide

#print axioms decode
#print axioms unique
#print axioms query_columns
#print axioms length_bound

end Gnomon.Signs
