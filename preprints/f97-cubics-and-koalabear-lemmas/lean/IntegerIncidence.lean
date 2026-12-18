/- KoalaBear, A = 178682. Lean 4.36.0, core only.
   The geometric input is explicit in Cover. No benchmark claim. -/
namespace Gnomon.IntegerIncidence

abbrev required (h : Nat) := 178682 - (131071 + h)
abbrev errors : Nat := 262144 - 178682
abbrev residual : Nat := 17383279256291626
abbrev limit : Nat := 4345819814072906

theorem strict_ratio (h : Nat) : errors < 2 * required h ↔ h ≤ 5879 := by
  unfold errors required
  omega

/-- Count the anchor together with all other marks. The strict ratio
    saves the anchor before any sum over components is taken. -/
theorem anchor (h m b : Nat) (hh : h ≤ 5879) (hb : 0 < b)
    (inc : (m - 1) * required h ≤ errors * b) : m ≤ 2 * b := by
  have lt := Nat.mul_lt_mul_of_pos_right ((strict_ratio h).mpr hh) hb
  rw [Nat.mul_assoc, Nat.mul_comm (required h) b, ← Nat.mul_assoc] at lt
  apply Nat.le_of_not_lt
  intro bad
  have low := Nat.mul_le_mul_right (required h) (show 2 * b ≤ m - 1 by omega)
  exact (Nat.not_lt_of_ge (Nat.le_trans low inc)) lt

/-- Cover h r d m encodes incidence data for m distinct marks covered
    in dimension at most r and total degree at most d.
    For an irreducible component use the largest number k in any
    error slice. An empty slice can be encoded by k = 0.
    Geometry must supply the degree bound and incidence inequality. -/
inductive Cover (h : Nat) : Nat → Nat → Nat → Prop
  | finite {d m} (count : m ≤ d) : Cover h 0 d m
  | weaken {r d m} (c : Cover h r d m) : Cover h (r+1) d m
  | union {r d e a b m} (left : Cover h r d a) (right : Cover h r e b)
      (covered : m ≤ a+b) : Cover h r (d+e) m
  | slice {r d e m k} (pos : 0 < d) (proper : e ≤ d)
      (cut : Cover h r e k)
      (inc : (m - 1) * required h ≤ errors * k) : Cover h (r+1) d m

theorem degree_count {h r d m : Nat} (hh : h ≤ 5879)
    (c : Cover h r d m) : m ≤ 2^r * d := by
  induction c with
  | finite count => simpa using count
  | weaken _ ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm]
    omega
  | union _ _ covered l r =>
    rw [Nat.mul_add]
    omega
  | @slice r d e m k pos proper _ inc ih =>
    have kd := Nat.le_trans ih (Nat.mul_le_mul_left (2^r) proper)
    have hb : 0 < 2^r * d := Nat.mul_pos (Nat.pow_pos (by decide)) pos
    have step := anchor h m (2^r * d) hh hb
      (Nat.le_trans inc (Nat.mul_le_mul_left errors kd))
    rw [Nat.pow_succ, Nat.mul_comm (2^r) 2, Nat.mul_assoc]
    exact step

theorem threshold : 4 * limit + 2 = residual ∧ residual < 4 * (limit+1) := by
  decide +kernel

theorem remaining {h d m : Nat} (hh : h ≤ 4049) (c : Cover h 2 d m)
    (hd : d ≤ limit) : m ≤ residual := by
  have count : m ≤ 4 * d := degree_count (by omega) c
  unfold limit at hd
  unfold residual
  omega

theorem total {h d m charged : Nat} (hh : h ≤ 4049)
    (c : Cover h 2 d m) (hd : d ≤ limit)
    (prior : charged ≤ 124974526304025732) :
    charged + m ≤ 142357805560317358 := by
  have t := remaining hh c hd
  unfold residual at t
  omega

theorem example_slack :
    residual - 4 * (2 * 200 * (2946 + 2946 * 2130706433)) =
      7339981408989226 := by decide +kernel

/-- An alternative to constructing a global surface. Each error node
    gets its own curve cover. Input pairs are (degree, mark count). -/
abbrev sumLimit : Nat := 378625205481287905905
abbrev uniformLimit : Nat := 4536498112689462

theorem slice_sum {h : Nat} (hh : h ≤ 4049) (xs : List (Nat × Nat))
    (cuts : ∀ x ∈ xs, Cover h 1 x.1 x.2) :
    (xs.map Prod.snd).sum ≤ 2 * (xs.map Prod.fst).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have one : x.2 ≤ 2*x.1 :=
      degree_count (by omega) (cuts x (by simp))
    have rest := ih (fun y hy => cuts y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem slice_threshold :
    2*sumLimit < residual*43562 ∧ residual*43562 ≤ 2*(sumLimit+1) ∧
    errors*uniformLimit ≤ sumLimit ∧ sumLimit < errors*(uniformLimit+1) :=
  by decide +kernel

theorem by_slices {h m : Nat} (hh : h ≤ 4049) (xs : List (Nat × Nat))
    (cuts : ∀ x ∈ xs, Cover h 1 x.1 x.2)
    (inc : (m-1)*required h ≤ (xs.map Prod.snd).sum)
    (hd : (xs.map Prod.fst).sum ≤ sumLimit) : m ≤ residual := by
  have hmin : 43562 ≤ required h := by unfold required; omega
  have lo := Nat.mul_le_mul_left (m-1) hmin
  have upper := slice_sum hh xs cuts
  unfold residual sumLimit at *
  omega

#print axioms strict_ratio
#print axioms anchor
#print axioms degree_count
#print axioms threshold
#print axioms remaining
#print axioms total
#print axioms example_slack
#print axioms slice_sum
#print axioms slice_threshold
#print axioms by_slices
end Gnomon.IntegerIncidence
