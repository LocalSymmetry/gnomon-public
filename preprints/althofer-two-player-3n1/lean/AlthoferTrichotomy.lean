/-
  AlthoferTrichotomy.lean — The Grand Trichotomy of the Althöfer 3n ± 1 Semigroup
  (Kernel-verified in Lean 4.36.0; zero `sorry`, zero custom axioms).

  Proves:
    1. Stronger Diamond Law (`diamond_neL_W_forces_L`):
         S(G(y)) = G(S(y)) ∧ y ≠ L ∧ G(y) = W → G(G(y)) = L   (works for BOTH y = W and y = D!)
    2. Pillar-2 Double-S Barrier (`double_S_L_barrier`):
         S(S(x)) = S(G(x)) ∧ S(S(x)) = L → x = L   (hence no parent of x can be D!)
    3. Exact Global Pillar-2 Classification (`exact_SS_eq_SG_iff`):
         For all odd n ≥ 3 with S(n) ≥ 3:
           S(S(n)) = S(G(n)) ↔ n % 16 = 7 ∨ n % 16 = 9 ∨ n % 32 = 3 ∨ n % 32 = 29  (density 3/8)
    4. The Grand Trichotomy (`grand_trichotomy`):
         For all odd n ≥ 3 with S(n) ≥ 3, EXACTLY ONE of three mutually exclusive cases holds:
           (I)   Pillar 1 (3/8): S(G(n)) = G(S(n))           [n % 32 ∈ {1, 13, 15, 17, 19, 31}]
           (II)  Pillar 2 (3/8): S(S(n)) = S(G(n))           [n % 32 ∈ {3, 7, 9, 23, 25, 29}]
           (III) High-v2 Seam (2/8): 16 ∣ (3n + σ(n))        [n % 16 ∈ {5, 11}]
         In particular, 100% of odd integers with v2(3n ± 1) ∈ {2, 3} (3/4 of O) obey an
         exact depth-2 semigroup confluence!
-/

import AlthoferGame

namespace AlthoferTrichotomy

open AlthoferGame

-- ============================================================================
-- SECTION 1: Abstract Pillar-1 (Stronger) & Pillar-2 Forcing Laws (Zero Axioms!)
-- ============================================================================

/-- Stronger Diamond Law: on any commuting diamond S(G(y)) = G(S(y)),
    y ≠ L ∧ G(y) = W forces G(G(y)) = L (unifying y = W and y = D without case-splitting!). -/
theorem diamond_neL_W_forces_L {V : Type} (Γ : TwoMoveGame V) {y : V}
    (hy : Γ.nonterm y) (hsy : Γ.nonterm (Γ.S y)) (hgy : Γ.nonterm (Γ.G y))
    (hcomm : Γ.S (Γ.G y) = Γ.G (Γ.S y))
    (hneL : Γ.val y ≠ .L) (hwg : Γ.val (Γ.G y) = .W) :
    Γ.val (Γ.G (Γ.G y)) = .L := by
  rcases val_cases Γ y with hw | hl | hd
  · exact diamond_WW_forces_L Γ hy hsy hgy hcomm hw hwg
  · exact absurd hl hneL
  · -- y = D and G(y) = W => S(y) = D => G(S(y)) ≠ L => S(G(y)) ≠ L => G(G(y)) = L!
    rcases (Γ.ax_D y hy).1 hd with ⟨_, _, hsD | hgD⟩
    · have hgs_neL : Γ.val (Γ.G (Γ.S y)) ≠ .L := ((Γ.ax_D (Γ.S y) hsy).1 hsD).2.1
      have hsg_neL : Γ.val (Γ.S (Γ.G y)) ≠ .L := by rw [hcomm]; exact hgs_neL
      exact G_L_of_W_S_ne_L Γ hgy hwg hsg_neL
    · rw [hwg] at hgD; exact absurd hgD (by decide)

/-- Pillar-2 Double-S Barrier: if S(S(x)) = S(G(x)) and S(S(x)) = L, then x = L! -/
theorem double_S_L_barrier {V : Type} (Γ : TwoMoveGame V) {x : V}
    (hx : Γ.nonterm x) (hsx : Γ.nonterm (Γ.S x)) (hgx : Γ.nonterm (Γ.G x))
    (hss : Γ.S (Γ.S x) = Γ.S (Γ.G x))
    (hL : Γ.val (Γ.S (Γ.S x)) = .L) :
    Γ.val x = .L := by
  have hs_W : Γ.val (Γ.S x) = .W := W_of_S_L Γ hsx hL
  have hsg_L : Γ.val (Γ.S (Γ.G x)) = .L := by rw [← hss]; exact hL
  have hg_W : Γ.val (Γ.G x) = .W := W_of_S_L Γ hgx hsg_L
  exact L_of_WW Γ hx hs_W hg_W

/-- Corollary: no parent of a Pillar-2 node whose S^2 is L can be a draw D! -/
theorem double_S_blocks_D_parent {V : Type} (Γ : TwoMoveGame V) {p x : V}
    (hp : Γ.nonterm p) (hx : Γ.nonterm x) (hsx : Γ.nonterm (Γ.S x)) (hgx : Γ.nonterm (Γ.G x))
    (hchild : Γ.S p = x ∨ Γ.G p = x)
    (hss : Γ.S (Γ.S x) = Γ.S (Γ.G x))
    (hL : Γ.val (Γ.S (Γ.S x)) = .L) :
    Γ.val p ≠ .D := by
  have hxL : Γ.val x = .L := double_S_L_barrier Γ hx hsx hgx hss hL
  intro hpD
  rcases (Γ.ax_D p hp).1 hpD with ⟨hs_neL, hg_neL, _⟩
  rcases hchild with h | h
  · rw [h] at hs_neL; exact hs_neL hxL
  · rw [h] at hg_neL; exact hg_neL hxL

-- ============================================================================
-- SECTION 2: Exact Global Pillar-2 Classification (S(S(n)) = S(G(n)))
-- ============================================================================

theorem SS_eq_SG_16k7 (k : Nat) : S_alt (S_alt (16 * k + 7)) = S_alt (G_alt (16 * k + 7)) := by
  have hS : S_alt (16 * k + 7) = 12 * k + 5 :=
    eval_S_3 (a := 2) (by omega) (by omega) (by omega)
  have hG : G_alt (16 * k + 7) = 24 * k + 11 := by
    rw [eval_G_3 (by omega)]; omega
  rw [hS, hG]
  unfold S_alt
  have h1 : (12 * k + 5) % 4 = 1 := by omega
  have h2 : ¬ ((24 * k + 11) % 4 = 1) := by omega
  simp only [h1, ↓reduceIte, h2]
  have e1 : 3 * (12 * k + 5) + 1 = 4 * (9 * k + 4) := by omega
  have e2 : 3 * (24 * k + 11) - 1 = 8 * (9 * k + 4) := by omega
  rw [e1, e2, oddPart_four_mul (by omega), oddPart_eight_mul (by omega)]

theorem SS_eq_SG_16k9 (k : Nat) : S_alt (S_alt (16 * k + 9)) = S_alt (G_alt (16 * k + 9)) := by
  have hS : S_alt (16 * k + 9) = 12 * k + 7 :=
    eval_S_1 (a := 2) (by omega) (by omega) (by omega)
  have hG : G_alt (16 * k + 9) = 24 * k + 13 := by
    rw [eval_G_1 (by omega)]; omega
  rw [hS, hG]
  unfold S_alt
  have h1 : ¬ ((12 * k + 7) % 4 = 1) := by omega
  have h2 : (24 * k + 13) % 4 = 1 := by omega
  simp only [h1, ↓reduceIte, h2]
  have e1 : 3 * (12 * k + 7) - 1 = 4 * (9 * k + 5) := by omega
  have e2 : 3 * (24 * k + 13) + 1 = 8 * (9 * k + 5) := by omega
  rw [e1, e2, oddPart_four_mul (by omega), oddPart_eight_mul (by omega)]

theorem SS_eq_SG_32k3 (k : Nat) : S_alt (S_alt (32 * k + 3)) = S_alt (G_alt (32 * k + 3)) := by
  have hS : S_alt (32 * k + 3) = 12 * k + 1 :=
    eval_S_3 (a := 3) (by omega) (by omega) (by omega)
  have hG : G_alt (32 * k + 3) = 48 * k + 5 := by
    rw [eval_G_3 (by omega)]; omega
  rw [hS, hG]
  unfold S_alt
  have h1 : (12 * k + 1) % 4 = 1 := by omega
  have h2 : (48 * k + 5) % 4 = 1 := by omega
  simp only [h1, ↓reduceIte, h2]
  have e1 : 3 * (12 * k + 1) + 1 = 4 * (9 * k + 1) := by omega
  have e2 : 3 * (48 * k + 5) + 1 = 16 * (9 * k + 1) := by omega
  rw [e1, e2, oddPart_four_mul (by omega), oddPart_sixteen_mul (by omega)]

theorem SS_eq_SG_32k29 (k : Nat) : S_alt (S_alt (32 * k + 29)) = S_alt (G_alt (32 * k + 29)) := by
  have hS : S_alt (32 * k + 29) = 12 * k + 11 :=
    eval_S_1 (a := 3) (by omega) (by omega) (by omega)
  have hG : G_alt (32 * k + 29) = 48 * k + 43 := by
    rw [eval_G_1 (by omega)]; omega
  rw [hS, hG]
  unfold S_alt
  have h1 : ¬ ((12 * k + 11) % 4 = 1) := by omega
  have h2 : ¬ ((48 * k + 43) % 4 = 1) := by omega
  simp only [h1, ↓reduceIte, h2]
  have e1 : 3 * (12 * k + 11) - 1 = 4 * (9 * k + 8) := by omega
  have e2 : 3 * (48 * k + 43) - 1 = 16 * (9 * k + 8) := by omega
  rw [e1, e2, oddPart_four_mul (by omega), oddPart_sixteen_mul (by omega)]

-- Exponent matching helper for Pillar-2 necessity
private theorem ss_exponents_eq {n s t a p q : Nat}
    (hs : s ≥ 3) (ha : a ≥ 2)
    (hsn_lo : 3 * n + 1 ≥ 2 ^ a * s) (hsn_hi : 3 * n ≤ 2 ^ a * s + 1)
    (hp_lo : 2 ^ p * t + 2 ^ a + 3 ≥ 9 * n) (hp_hi : 2 ^ p * t ≤ 9 * n + 2 ^ a + 3)
    (hq_lo : 2 ^ q * t + 5 ≥ 9 * n) (hq_hi : 2 ^ q * t ≤ 9 * n + 5) :
    p = q := by
  have h2a : 2 ^ a ≥ 4 := by
    have : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    omega
  have h9n : 9 * n + 3 ≥ 9 * 2 ^ a := by
    have h1 : 3 * (2 ^ a * s) ≥ 9 * 2 ^ a := by
      have := Nat.mul_le_mul_left (2 ^ a) hs; omega
    omega
  by_cases hgt : p ≥ q + 1
  · have hpow : 2 * 2 ^ q ≤ 2 ^ p := by
      have h1 : 2 ^ (q + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hgt
      rw [Nat.pow_succ] at h1; omega
    have hmul : 2 * (2 ^ q * t) ≤ 2 ^ p * t := by
      have h1 := Nat.mul_le_mul_right t hpow
      rw [Nat.mul_assoc] at h1; exact h1
    omega
  · by_cases hlt : q ≥ p + 1
    · have hpow : 2 * 2 ^ p ≤ 2 ^ q := by
        have h1 : 2 ^ (p + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hlt
        rw [Nat.pow_succ] at h1; omega
      have hmul : 2 * (2 ^ p * t) ≤ 2 ^ q * t := by
        have h1 := Nat.mul_le_mul_right t hpow
        rw [Nat.mul_assoc] at h1; exact h1
      omega
    · omega

private theorem pow2_eq_4 {a : Nat} (h : 2 ^ a = 4) : a = 2 := by
  match a with
  | 0 => simp at h | 1 => simp at h | 2 => rfl
  | a + 3 =>
    have : 2 ^ 3 ≤ 2 ^ (a + 3) := Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ a + 3)
    omega

private theorem pow2_eq_8 {a : Nat} (h : 2 ^ a = 8) : a = 3 := by
  match a with
  | 0 => simp at h | 1 => simp at h | 2 => simp at h | 3 => rfl
  | a + 4 =>
    have : 2 ^ 4 ≤ 2 ^ (a + 4) := Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ a + 4)
    omega

/-- Theorem (Exact Global Pillar-2 Classification):
    For ALL odd n ≥ 3 with S(n) ≥ 3:
      S(S(n)) = S(G(n)) ↔ n % 16 = 7 ∨ n % 16 = 9 ∨ n % 32 = 3 ∨ n % 32 = 29. -/
theorem exact_SS_eq_SG_iff {n : Nat} (hn : n % 2 = 1) (hge : n ≥ 3) (hS3 : S_alt n ≥ 3) :
    S_alt (S_alt n) = S_alt (G_alt n) ↔
      (n % 16 = 7 ∨ n % 16 = 9 ∨ n % 32 = 3 ∨ n % 32 = 29) := by
  constructor
  · intro hss
    by_cases h4 : n % 4 = 1
    · have hS_def : S_alt n = oddPart (3 * n + 1) := by unfold S_alt; simp [h4]
      have hG_def : G_alt n = (3 * n - 1) / 2 := eval_G_1 h4
      rcases exists_pow2_mul_oddPart (n := 3 * n + 1) (by omega) with ⟨a, ha_eq⟩
      rw [← hS_def] at ha_eq
      have ha_ge2 : a ≥ 2 := by
        match a with
        | 0 => simp at ha_eq; have := S_alt_odd hn; omega
        | 1 => simp at ha_eq; have := S_alt_odd hn; omega
        | a + 2 => omega
      let s := S_alt n; let g := G_alt n; let t := S_alt (G_alt n)
      have ha_s : 3 * n + 1 = 2 ^ a * s := ha_eq
      have hs_odd : s % 2 = 1 := S_alt_odd hn
      have hg_odd : g % 2 = 1 := G_alt_odd hn
      have h2g : 2 * g = 3 * n - 1 := by omega
      have h2a_ge4 : 2 ^ a ≥ 4 := by
        have : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha_ge2
        omega
      -- Express 2^(a+c) * t from S(s) = t, and 2^(b+1) * t from S(g) = t
      by_cases hs4 : s % 4 = 1
      · have hSs : S_alt s = oddPart (3 * s + 1) := by unfold S_alt; simp [hs4]
        rcases exists_pow2_mul_oddPart (n := 3 * s + 1) (by omega) with ⟨c, hc⟩
        rw [← hSs, hss] at hc
        have hp_eq : 2 ^ (a + c) * t = 9 * n + 3 + 2 ^ a := by
          rw [Nat.pow_add, Nat.mul_assoc, ← hc, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, ← ha_s]; omega
        by_cases hg4 : g % 4 = 1
        · have hSg : S_alt g = oddPart (3 * g + 1) := by unfold S_alt; simp [hg4]
          rcases exists_pow2_mul_oddPart (n := 3 * g + 1) (by omega) with ⟨b, hb⟩
          rw [← hSg] at hb
          have hq_eq : 2 ^ (b + 1) * t = 9 * n - 1 := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc, ← hb]; omega
          have heq := ss_exponents_eq (n := n) (s := s) (t := t) (a := a) (p := a + c) (q := b + 1)
            hS3 ha_ge2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [heq] at hp_eq; omega
        · have hSg : S_alt g = oddPart (3 * g - 1) := by unfold S_alt; simp [hg4]
          rcases exists_pow2_mul_oddPart (n := 3 * g - 1) (by omega) with ⟨b, hb⟩
          rw [← hSg] at hb
          have hq_eq : 2 ^ (b + 1) * t = 9 * n - 5 := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc, ← hb]; omega
          have heq := ss_exponents_eq (n := n) (s := s) (t := t) (a := a) (p := a + c) (q := b + 1)
            hS3 ha_ge2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [heq] at hp_eq; omega
      · have hs4' : s % 4 = 3 := by omega
        have hSs : S_alt s = oddPart (3 * s - 1) := by unfold S_alt; simp [hs4]
        rcases exists_pow2_mul_oddPart (n := 3 * s - 1) (by omega) with ⟨c, hc⟩
        rw [← hSs, hss] at hc
        have hp_eq : 2 ^ (a + c) * t + 2 ^ a = 9 * n + 3 := by
          rw [Nat.pow_add, Nat.mul_assoc, ← hc]
          have h1 : 2 ^ a * (3 * s - 1) + 2 ^ a = 2 ^ a * (3 * s - 1 + 1) := by rw [Nat.mul_add]; simp
          have h2 : 3 * s - 1 + 1 = 3 * s := by omega
          rw [h1, h2, Nat.mul_left_comm, ← ha_s]; omega
        by_cases hg4 : g % 4 = 1
        · have hSg : S_alt g = oddPart (3 * g + 1) := by unfold S_alt; simp [hg4]
          rcases exists_pow2_mul_oddPart (n := 3 * g + 1) (by omega) with ⟨b, hb⟩
          rw [← hSg] at hb
          have hq_eq : 2 ^ (b + 1) * t = 9 * n - 1 := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc, ← hb]; omega
          have heq := ss_exponents_eq (n := n) (s := s) (t := t) (a := a) (p := a + c) (q := b + 1)
            hS3 ha_ge2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [heq] at hp_eq
          have ha2 : a = 2 := pow2_eq_4 (by omega)
          subst ha2; omega
        · have hSg : S_alt g = oddPart (3 * g - 1) := by unfold S_alt; simp [hg4]
          rcases exists_pow2_mul_oddPart (n := 3 * g - 1) (by omega) with ⟨b, hb⟩
          rw [← hSg] at hb
          have hq_eq : 2 ^ (b + 1) * t = 9 * n - 5 := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc, ← hb]; omega
          have heq := ss_exponents_eq (n := n) (s := s) (t := t) (a := a) (p := a + c) (q := b + 1)
            hS3 ha_ge2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [heq] at hp_eq
          have ha3 : a = 3 := pow2_eq_8 (by omega)
          subst ha3; omega
    · -- n ≡ 3 (mod 4)
      have h4' : n % 4 = 3 := by omega
      have hS_def : S_alt n = oddPart (3 * n - 1) := by unfold S_alt; simp [h4]
      have hG_def : G_alt n = (3 * n + 1) / 2 := eval_G_3 h4'
      rcases exists_pow2_mul_oddPart (n := 3 * n - 1) (by omega) with ⟨a, ha_eq⟩
      rw [← hS_def] at ha_eq
      have ha_ge2 : a ≥ 2 := by
        match a with
        | 0 => simp at ha_eq; have := S_alt_odd hn; omega
        | 1 => simp at ha_eq; have := S_alt_odd hn; omega
        | a + 2 => omega
      let s := S_alt n; let g := G_alt n; let t := S_alt (G_alt n)
      have ha_s : 3 * n - 1 = 2 ^ a * s := ha_eq
      have hs_odd : s % 2 = 1 := S_alt_odd hn
      have hg_odd : g % 2 = 1 := G_alt_odd hn
      have h2g : 2 * g = 3 * n + 1 := by omega
      have h2a_ge4 : 2 ^ a ≥ 4 := by
        have : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha_ge2
        omega
      by_cases hs4 : s % 4 = 1
      · have hSs : S_alt s = oddPart (3 * s + 1) := by unfold S_alt; simp [hs4]
        rcases exists_pow2_mul_oddPart (n := 3 * s + 1) (by omega) with ⟨c, hc⟩
        rw [← hSs, hss] at hc
        have hp_eq : 2 ^ (a + c) * t + 3 = 9 * n + 2 ^ a := by
          rw [Nat.pow_add, Nat.mul_assoc, ← hc, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, ← ha_s]; omega
        by_cases hg4 : g % 4 = 1
        · have hSg : S_alt g = oddPart (3 * g + 1) := by unfold S_alt; simp [hg4]
          rcases exists_pow2_mul_oddPart (n := 3 * g + 1) (by omega) with ⟨b, hb⟩
          rw [← hSg] at hb
          have hq_eq : 2 ^ (b + 1) * t = 9 * n + 5 := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc, ← hb]; omega
          have heq := ss_exponents_eq (n := n) (s := s) (t := t) (a := a) (p := a + c) (q := b + 1)
            hS3 ha_ge2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [heq] at hp_eq
          have ha3 : a = 3 := pow2_eq_8 (by omega)
          subst ha3; omega
        · have hSg : S_alt g = oddPart (3 * g - 1) := by unfold S_alt; simp [hg4]
          rcases exists_pow2_mul_oddPart (n := 3 * g - 1) (by omega) with ⟨b, hb⟩
          rw [← hSg] at hb
          have hq_eq : 2 ^ (b + 1) * t = 9 * n + 1 := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc, ← hb]; omega
          have heq := ss_exponents_eq (n := n) (s := s) (t := t) (a := a) (p := a + c) (q := b + 1)
            hS3 ha_ge2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [heq] at hp_eq
          have ha2 : a = 2 := pow2_eq_4 (by omega)
          subst ha2; omega
      · have hs4' : s % 4 = 3 := by omega
        have hSs : S_alt s = oddPart (3 * s - 1) := by unfold S_alt; simp [hs4]
        rcases exists_pow2_mul_oddPart (n := 3 * s - 1) (by omega) with ⟨c, hc⟩
        rw [← hSs, hss] at hc
        have hp_eq : 2 ^ (a + c) * t + 2 ^ a + 3 = 9 * n := by
          rw [Nat.pow_add, Nat.mul_assoc, ← hc]
          have h1 : 2 ^ a * (3 * s - 1) + 2 ^ a = 2 ^ a * (3 * s - 1 + 1) := by rw [Nat.mul_add]; simp
          have h2 : 3 * s - 1 + 1 = 3 * s := by omega
          have h3 : 2 ^ a * (3 * s) = 3 * (2 ^ a * s) := Nat.mul_left_comm _ _ _
          rw [h1, h2, h3, ← ha_s]; omega
        by_cases hg4 : g % 4 = 1
        · have hSg : S_alt g = oddPart (3 * g + 1) := by unfold S_alt; simp [hg4]
          rcases exists_pow2_mul_oddPart (n := 3 * g + 1) (by omega) with ⟨b, hb⟩
          rw [← hSg] at hb
          have hq_eq : 2 ^ (b + 1) * t = 9 * n + 5 := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc, ← hb]; omega
          have heq := ss_exponents_eq (n := n) (s := s) (t := t) (a := a) (p := a + c) (q := b + 1)
            hS3 ha_ge2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [heq] at hp_eq; omega
        · have hSg : S_alt g = oddPart (3 * g - 1) := by unfold S_alt; simp [hg4]
          rcases exists_pow2_mul_oddPart (n := 3 * g - 1) (by omega) with ⟨b, hb⟩
          rw [← hSg] at hb
          have hq_eq : 2 ^ (b + 1) * t = 9 * n + 1 := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc, ← hb]; omega
          have heq := ss_exponents_eq (n := n) (s := s) (t := t) (a := a) (p := a + c) (q := b + 1)
            hS3 ha_ge2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [heq] at hp_eq; omega
  · intro hmod
    rcases hmod with h | h | h | h
    · have hk : n = 16 * (n / 16) + 7 := by omega
      rw [hk]; exact SS_eq_SG_16k7 (n / 16)
    · have hk : n = 16 * (n / 16) + 9 := by omega
      rw [hk]; exact SS_eq_SG_16k9 (n / 16)
    · have hk : n = 32 * (n / 32) + 3 := by omega
      rw [hk]; exact SS_eq_SG_32k3 (n / 32)
    · have hk : n = 32 * (n / 32) + 29 := by omega
      rw [hk]; exact SS_eq_SG_32k29 (n / 32)

-- ============================================================================
-- SECTION 3: The Grand Trichotomy of O (3/8 Pillar 1 + 3/8 Pillar 2 + 2/8 Seam!)
-- ============================================================================

def isHighV2Seam (n : Nat) : Prop :=
  (n % 4 = 1 ∧ (3 * n + 1) % 16 = 0) ∨ (n % 4 = 3 ∧ (3 * n - 1) % 16 = 0)

theorem isHighV2Seam_iff {n : Nat} (hn : n % 2 = 1) :
    isHighV2Seam n ↔ (n % 16 = 5 ∨ n % 16 = 11) := by
  unfold isHighV2Seam; omega

/-- Theorem (The Grand Trichotomy):
    Every odd integer n ≥ 3 with S(n) ≥ 3 satisfies AT LEAST ONE — and pairwise EXCLUSIVELY —
    of Pillar 1 (SG = GS, 3/8), Pillar 2 (SS = SG, 3/8), or High-v2 Seam (16 ∣ 3n±1, 2/8). -/
theorem grand_trichotomy {n : Nat} (hn : n % 2 = 1) (hge : n ≥ 3) (hS3 : S_alt n ≥ 3) :
    (S_alt (G_alt n) = G_alt (S_alt n) ∨ S_alt (S_alt n) = S_alt (G_alt n) ∨ isHighV2Seam n) ∧
    ¬ (S_alt (G_alt n) = G_alt (S_alt n) ∧ S_alt (S_alt n) = S_alt (G_alt n)) ∧
    ¬ (S_alt (G_alt n) = G_alt (S_alt n) ∧ isHighV2Seam n) ∧
    ¬ (S_alt (S_alt n) = S_alt (G_alt n) ∧ isHighV2Seam n) := by
  have h1 := exact_commuting_iff hn hge hS3
  have h2 := exact_SS_eq_SG_iff hn hge hS3
  have h3 := isHighV2Seam_iff hn
  rw [h1, h2, h3]
  omega

end AlthoferTrichotomy

#print axioms AlthoferTrichotomy.diamond_neL_W_forces_L
#print axioms AlthoferTrichotomy.double_S_L_barrier
#print axioms AlthoferTrichotomy.double_S_blocks_D_parent
#print axioms AlthoferTrichotomy.exact_SS_eq_SG_iff
#print axioms AlthoferTrichotomy.grand_trichotomy
