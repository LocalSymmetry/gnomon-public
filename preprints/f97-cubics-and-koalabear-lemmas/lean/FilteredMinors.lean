/- A triangular factorization certifies many nonsingular submatrices at once.
Only zero, addition with identity, and multiplication with no zero divisors
are needed here. In particular no determinant expansion is involved. -/
set_option autoImplicit false
namespace Gnomon.Minors

variable {K : Type} [Zero K] [Add K] [Mul K]

structure Laws (K : Type) [Zero K] [Add K] [Mul K] : Prop where
  az : ∀ x : K, x + 0 = x
  za : ∀ x : K, 0 + x = x
  mz : ∀ x : K, x * 0 = 0
  zm : ∀ x : K, 0 * x = 0
  cancel : ∀ a x : K, a ≠ 0 → a*x = 0 → x = 0

def dot (a x : Nat → K) : Nat → K
  | 0 => 0
  | n+1 => dot a x n + a n * x n

def act (n : Nat) (A : Nat → Nat → K) (x : Nat → K) (i : Nat) :=
  dot (A i) x n

theorem all_zero (law : Laws K) (a x : Nat → K) (n : Nat)
    (h : ∀ j, j < n → a j * x j = 0) : dot a x n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot, h n (by omega), law.az]
    exact ih (fun j hj => h j (by omega))

theorem isolate (law : Laws K) (a x : Nat → K) (n i : Nat) (hi : i < n)
    (h : ∀ j, j < n → j ≠ i → a j * x j = 0) :
    dot a x n = a i * x i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = i
    · subst n
      rw [dot, all_zero law a x i (fun j hj => h j (by omega) (by omega)), law.za]
    · rw [dot, h n (by omega) e, law.az]
      exact ih (by omega) (fun j hj => h j (by omega))

/-- A set of row indices closed under all nonzero entries to the left
of its diagonal inherits forward substitution from the original system. -/
theorem forward (law : Laws K) (n : Nat) (L : Nat → Nat → K) (S : Nat → Prop)
    (diag : ∀ i, i < n → L i i ≠ 0)
    (low : ∀ i j, i < j → j < n → L i j = 0)
    (down : ∀ i j, i < n → S i → j < i → L i j ≠ 0 → S j)
    (y : Nat → K) (hy : ∀ i, i < n → S i → act n L y i = 0)
    (i : Nat) (hi : i < n) (si : S i) : y i = 0 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    apply law.cancel _ _ (diag i hi)
    have off : ∀ j, j < n → j ≠ i → L i j * y j = 0 := by
      intro j hj hne
      by_cases ez : L i j = 0
      · rw [ez, law.zm]
      have lt : j < i := by
        by_cases h : i < j
        · exact False.elim (ez (low i j h hj))
        · omega
      rw [ih j lt hj (down i j hi si lt ez), law.mz]
    rw [← isolate law (L i) y n i hi off]
    exact hy i hi si

theorem backward (law : Laws K) (n : Nat) (U : Nat → Nat → K) (S : Nat → Prop)
    (diag : ∀ i, i < n → U i i ≠ 0)
    (up : ∀ i j, j < i → i < n → U i j = 0)
    (x : Nat → K) (support : ∀ i, i < n → ¬S i → x i = 0)
    (hx : ∀ i, i < n → S i → act n U x i = 0)
    (i : Nat) (hi : i < n) : x i = 0 := by
  by_cases si : S i
  · apply law.cancel _ _ (diag i hi)
    have off : ∀ j, j < n → j ≠ i → U i j * x j = 0 := by
      intro j hj hne
      by_cases lt : j < i
      · rw [up i j lt hi, law.zm]
      have gt : i < j := by omega
      rw [backward law n U S diag up x support hx j hj, law.mz]
    rw [← isolate law (U i) x n i hi off]
    exact hx i hi si
  · exact support i hi si
termination_by n - i
decreasing_by omega

def active (v w : Nat → Nat) (J m u i : Nat) : Prop :=
  J ≤ u + v i ∧ u + w i < J + m

/-- The original matrix is specified by its action on vectors. For each cut
the selected rows detect every nonzero vector supported on selected columns.
The order on the row weights need only hold on the support of L. -/
theorem all_cuts (law : Laws K) (n : Nat) (A L U : Nat → Nat → K)
    (v w : Nat → Nat)
    (factor : ∀ x i, i < n → act n A x i = act n L (act n U x) i)
    (ld : ∀ i, i < n → L i i ≠ 0)
    (ud : ∀ i, i < n → U i i ≠ 0)
    (low : ∀ i j, i < j → j < n → L i j = 0)
    (up : ∀ i j, j < i → i < n → U i j = 0)
    (col : ∀ i j, j < i → i < n → v i ≤ v j)
    (row : ∀ i j, j < i → i < n → L i j ≠ 0 → w j ≤ w i)
    (J m u : Nat) (x : Nat → K)
    (support : ∀ i, i < n → ¬active v w J m u i → x i = 0)
    (hx : ∀ i, i < n → active v w J m u i → act n A x i = 0) :
    ∀ i, i < n → x i = 0 := by
  have down : ∀ i j, i < n → active v w J m u i → j < i →
      L i j ≠ 0 → active v w J m u j := by
    intro i j hi si hj hn
    have hc := col i j hj hi
    have hr := row i j hj hi hn
    unfold active at si ⊢
    omega
  apply backward law n U _ ud up x support
  apply forward law n L _ ld low down
  intro i hi si
  rw [← factor x i hi]
  exact hx i hi si

#print axioms all_cuts
end Gnomon.Minors
