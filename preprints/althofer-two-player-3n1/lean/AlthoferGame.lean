/-
  AlthoferGame.lean — Kernel-Verified Theorems on the Althöfer Two-Player 3n ± 1 Game
  (PPL 119; Althöfer, Hartisch & Zipproth, ACG 2023 / LNCS 14528).

  Zero external dependencies (pure Lean 4.36.0 Init). Zero `sorry`, zero custom axioms.

  Contents:
    Part I   : Abstract two-move impartial game (W / L / D Zermelo axioms)
               - Diamond-Rail Theorems (WW -> L, no WWW, no WWD, WD -> D, DW_S -> L)
               - 3-Diamond S-Row Rigidity Theorem (fixes all 8 patch vertices)
               - Inductive 3-Diamond D-Escalator Step
               - Abstract Contraction Traps (3-Diamond min(D) Trap + Non-Diamond S-Drop Traps A & B)
    Part II  : Concrete Althöfer (S, G) arithmetic on Nat
               - Odd-part preservation, strict descent S(n) < n, strict growth n < G(n)
               - Injectivity of G, 3-adic predecessor obstruction (3 ∤ S(n), 3 ∤ G(n))
               - Exact Universal Commuting Classification:
                   S(G(n)) = G(S(n)) ↔ n % 16 ∈ {1, 15} ∨ n % 32 ∈ {13, 19} (for odd n ≥ 3, S(n) ≥ 3)
               - Concrete 3-Diamond Escalator Families (64k + 1, 64k + 63)
    Part III : Kernel-Verified Universal min(D) Exclusion Theorems (5/64 = 7.8125% of all odd Nat!)
               - No n = 128k + 41, 128k + 55, 128k + 73, 128k + 87 (k ≥ 0) can ever be min(D)
               - No n = 256k + 51, 256k + 205 (k ≥ 0) can ever be min(D)
-/

namespace AlthoferGame

-- ============================================================================
-- PART I: Abstract Two-Move Impartial Game & Zermelo Forcing Theorems
-- ============================================================================

inductive Outcome where
  | W
  | L
  | D
  deriving DecidableEq, Repr

structure TwoMoveGame (V : Type) where
  S : V → V
  G : V → V
  val : V → Outcome
  nonterm : V → Prop
  ax_W : ∀ x, nonterm x → (val x = .W ↔ val (S x) = .L ∨ val (G x) = .L)
  ax_L : ∀ x, nonterm x → (val x = .L ↔ val (S x) = .W ∧ val (G x) = .W)
  ax_D : ∀ x, nonterm x →
    (val x = .D ↔ val (S x) ≠ .L ∧ val (G x) ≠ .L ∧ (val (S x) = .D ∨ val (G x) = .D))

section AbstractTheorems

variable {V : Type} (Γ : TwoMoveGame V)

theorem val_cases (x : V) : Γ.val x = .W ∨ Γ.val x = .L ∨ Γ.val x = .D := by
  cases h : Γ.val x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem W_of_S_L {x : V} (hx : Γ.nonterm x) (h : Γ.val (Γ.S x) = .L) : Γ.val x = .W :=
  (Γ.ax_W x hx).2 (Or.inl h)

theorem W_of_G_L {x : V} (hx : Γ.nonterm x) (h : Γ.val (Γ.G x) = .L) : Γ.val x = .W :=
  (Γ.ax_W x hx).2 (Or.inr h)

theorem L_of_WW {x : V} (hx : Γ.nonterm x) (hs : Γ.val (Γ.S x) = .W) (hg : Γ.val (Γ.G x) = .W) :
    Γ.val x = .L :=
  (Γ.ax_L x hx).2 ⟨hs, hg⟩

theorem S_W_of_L {x : V} (hx : Γ.nonterm x) (h : Γ.val x = .L) : Γ.val (Γ.S x) = .W :=
  ((Γ.ax_L x hx).1 h).1

theorem G_W_of_L {x : V} (hx : Γ.nonterm x) (h : Γ.val x = .L) : Γ.val (Γ.G x) = .W :=
  ((Γ.ax_L x hx).1 h).2

theorem G_L_of_W_S_ne_L {x : V} (hx : Γ.nonterm x) (hw : Γ.val x = .W) (hs : Γ.val (Γ.S x) ≠ .L) :
    Γ.val (Γ.G x) = .L := by
  rcases (Γ.ax_W x hx).1 hw with h | h
  · exact absurd h hs
  · exact h

theorem S_L_of_W_G_ne_L {x : V} (hx : Γ.nonterm x) (hw : Γ.val x = .W) (hg : Γ.val (Γ.G x) ≠ .L) :
    Γ.val (Γ.S x) = .L := by
  rcases (Γ.ax_W x hx).1 hw with h | h
  · exact h
  · exact absurd h hg

/-- Theorem 1 (Diamond-Rail, G-direction):
    If S(G(x)) = G(S(x)), x ∈ W, and G(x) ∈ W, then G(G(x)) ∈ L. -/
theorem diamond_WW_forces_L {x : V}
    (hx : Γ.nonterm x) (hsx : Γ.nonterm (Γ.S x)) (hgx : Γ.nonterm (Γ.G x))
    (hcomm : Γ.S (Γ.G x) = Γ.G (Γ.S x))
    (hwx : Γ.val x = .W) (hwgx : Γ.val (Γ.G x) = .W) :
    Γ.val (Γ.G (Γ.G x)) = .L := by
  have hs_L : Γ.val (Γ.S x) = .L :=
    S_L_of_W_G_ne_L Γ hx hwx (by rw [hwgx]; decide)
  have hgs_W : Γ.val (Γ.G (Γ.S x)) = .W := G_W_of_L Γ hsx hs_L
  have hsg_W : Γ.val (Γ.S (Γ.G x)) = .W := by rw [hcomm]; exact hgs_W
  exact G_L_of_W_S_ne_L Γ hgx hwgx (by rw [hsg_W]; decide)

theorem diamond_no_WWW {x : V}
    (hx : Γ.nonterm x) (hsx : Γ.nonterm (Γ.S x)) (hgx : Γ.nonterm (Γ.G x))
    (hcomm : Γ.S (Γ.G x) = Γ.G (Γ.S x))
    (hwx : Γ.val x = .W) (hwgx : Γ.val (Γ.G x) = .W) :
    Γ.val (Γ.G (Γ.G x)) ≠ .W := by
  rw [diamond_WW_forces_L Γ hx hsx hgx hcomm hwx hwgx]; decide

theorem diamond_no_WWD {x : V}
    (hx : Γ.nonterm x) (hsx : Γ.nonterm (Γ.S x)) (hgx : Γ.nonterm (Γ.G x))
    (hcomm : Γ.S (Γ.G x) = Γ.G (Γ.S x))
    (hwx : Γ.val x = .W) (hwgx : Γ.val (Γ.G x) = .W) :
    Γ.val (Γ.G (Γ.G x)) ≠ .D := by
  rw [diamond_WW_forces_L Γ hx hsx hgx hcomm hwx hwgx]; decide

/-- Theorem 2 (Diamond-Rail, WD -> D):
    If S(G(x)) = G(S(x)), x ∈ W, and G(x) ∈ D, then G(G(x)) ∈ D. -/
theorem diamond_WD_forces_D {x : V}
    (hx : Γ.nonterm x) (hsx : Γ.nonterm (Γ.S x)) (hgx : Γ.nonterm (Γ.G x))
    (hcomm : Γ.S (Γ.G x) = Γ.G (Γ.S x))
    (hwx : Γ.val x = .W) (hdgx : Γ.val (Γ.G x) = .D) :
    Γ.val (Γ.G (Γ.G x)) = .D := by
  have hs_L : Γ.val (Γ.S x) = .L :=
    S_L_of_W_G_ne_L Γ hx hwx (by rw [hdgx]; decide)
  have hsg_W : Γ.val (Γ.S (Γ.G x)) = .W := by
    rw [hcomm]; exact G_W_of_L Γ hsx hs_L
  rcases (Γ.ax_D (Γ.G x) hgx).1 hdgx with ⟨_, _, hD | hD⟩
  · rw [hsg_W] at hD; exact absurd hD (by decide)
  · exact hD

/-- Theorem 3 (Diamond-Rail, S-direction):
    If S(G(x)) = G(S(x)), x ∈ D, and S(x) ∈ W, then S(S(x)) ∈ L. -/
theorem diamond_DW_S_forces_L {x : V}
    (hx : Γ.nonterm x) (hsx : Γ.nonterm (Γ.S x)) (hgx : Γ.nonterm (Γ.G x))
    (hcomm : Γ.S (Γ.G x) = Γ.G (Γ.S x))
    (hdx : Γ.val x = .D) (hwsx : Γ.val (Γ.S x) = .W) :
    Γ.val (Γ.S (Γ.S x)) = .L := by
  rcases (Γ.ax_D x hx).1 hdx with ⟨_, _, hsD | hgD⟩
  · rw [hwsx] at hsD; exact absurd hsD (by decide)
  · have hsg_ne_L : Γ.val (Γ.S (Γ.G x)) ≠ .L := ((Γ.ax_D (Γ.G x) hgx).1 hgD).1
    have hgs_ne_L : Γ.val (Γ.G (Γ.S x)) ≠ .L := by rw [← hcomm]; exact hsg_ne_L
    exact S_L_of_W_G_ne_L Γ hsx hwsx hgs_ne_L

/-- Theorem 4 (3-Diamond S-Row Rigidity):
    On a commuting 3-diamond patch rooted at x, having BOTH S(x) = W and S(G(x)) = W
    uniquely determines ALL 6 remaining vertices of the patch, and in particular forces x = W. -/
theorem three_diamond_srow_rigidity {x : V}
    (hx : Γ.nonterm x) (hsx : Γ.nonterm (Γ.S x)) (hgx : Γ.nonterm (Γ.G x))
    (hsgx : Γ.nonterm (Γ.S (Γ.G x))) (hssx : Γ.nonterm (Γ.S (Γ.S x)))
    (hggx : Γ.nonterm (Γ.G (Γ.G x)))
    (hc1 : Γ.S (Γ.G x) = Γ.G (Γ.S x))
    (hc2 : Γ.S (Γ.G (Γ.S x)) = Γ.G (Γ.S (Γ.S x)))
    (hc3 : Γ.S (Γ.G (Γ.G x)) = Γ.G (Γ.S (Γ.G x)))
    (hw_s : Γ.val (Γ.S x) = .W)
    (hw_sg : Γ.val (Γ.S (Γ.G x)) = .W) :
    Γ.val (Γ.S (Γ.S x)) = .L ∧
    Γ.val (Γ.S (Γ.S (Γ.G x))) = .W ∧
    Γ.val (Γ.G (Γ.S (Γ.G x))) = .L ∧
    Γ.val (Γ.G (Γ.G x)) = .W ∧
    Γ.val (Γ.G x) = .L ∧
    Γ.val x = .W := by
  have hgs_W : Γ.val (Γ.G (Γ.S x)) = .W := by rw [← hc1]; exact hw_sg
  have hss_L : Γ.val (Γ.S (Γ.S x)) = .L :=
    S_L_of_W_G_ne_L Γ hsx hw_s (by rw [hgs_W]; decide)
  have hgss_W : Γ.val (Γ.G (Γ.S (Γ.S x))) = .W := G_W_of_L Γ hssx hss_L
  have hssg_W : Γ.val (Γ.S (Γ.S (Γ.G x))) = .W := by
    rw [hc1, hc2]; exact hgss_W
  have hgsg_L : Γ.val (Γ.G (Γ.S (Γ.G x))) = .L :=
    G_L_of_W_S_ne_L Γ hsgx hw_sg (by rw [hssg_W]; decide)
  have hsgg_L : Γ.val (Γ.S (Γ.G (Γ.G x))) = .L := by
    rw [hc3]; exact hgsg_L
  have hgg_W : Γ.val (Γ.G (Γ.G x)) = .W := W_of_S_L Γ hggx hsgg_L
  have hg_L : Γ.val (Γ.G x) = .L := L_of_WW Γ hgx hw_sg hgg_W
  have hx_W : Γ.val x = .W := W_of_G_L Γ hx hg_L
  exact ⟨hss_L, hssg_W, hgsg_L, hgg_W, hg_L, hx_W⟩

/-- Theorem 5 (Inductive 3-Diamond D-Escalator Step):
    On a commuting 3-diamond patch, if x ∈ D and S(x) ∈ W, then:
      G(x) ∈ D, S(G(x)) ∈ D, S(S(x)) ∈ L, and S(S(G(x))) ∈ W.
    Notice (S(G(x)) ∈ D ∧ S(S(G(x))) ∈ W) reproduces the exact hypothesis shifted by S ∘ G! -/
theorem three_diamond_D_escalator {x : V}
    (hx : Γ.nonterm x) (hsx : Γ.nonterm (Γ.S x)) (hgx : Γ.nonterm (Γ.G x))
    (hsgx : Γ.nonterm (Γ.S (Γ.G x))) (hssx : Γ.nonterm (Γ.S (Γ.S x)))
    (hggx : Γ.nonterm (Γ.G (Γ.G x)))
    (hc1 : Γ.S (Γ.G x) = Γ.G (Γ.S x))
    (hc2 : Γ.S (Γ.G (Γ.S x)) = Γ.G (Γ.S (Γ.S x)))
    (hc3 : Γ.S (Γ.G (Γ.G x)) = Γ.G (Γ.S (Γ.G x)))
    (hd_x : Γ.val x = .D)
    (hw_s : Γ.val (Γ.S x) = .W) :
    Γ.val (Γ.G x) = .D ∧
    Γ.val (Γ.S (Γ.G x)) = .D ∧
    Γ.val (Γ.S (Γ.S x)) = .L ∧
    Γ.val (Γ.S (Γ.S (Γ.G x))) = .W := by
  have hg_D : Γ.val (Γ.G x) = .D := by
    rcases (Γ.ax_D x hx).1 hd_x with ⟨_, _, hsD | hgD⟩
    · rw [hw_s] at hsD; exact absurd hsD (by decide)
    · exact hgD
  have hsg_ne_L : Γ.val (Γ.S (Γ.G x)) ≠ .L := ((Γ.ax_D (Γ.G x) hgx).1 hg_D).1
  have hsg_D : Γ.val (Γ.S (Γ.G x)) = .D := by
    rcases val_cases Γ (Γ.S (Γ.G x)) with hw_sg | hl_sg | hd_sg
    · have hrig := three_diamond_srow_rigidity Γ hx hsx hgx hsgx hssx hggx hc1 hc2 hc3 hw_s hw_sg
      have hx_W := hrig.2.2.2.2.2
      rw [hd_x] at hx_W; exact absurd hx_W (by decide)
    · exact absurd hl_sg hsg_ne_L
    · exact hd_sg
  have hss_L : Γ.val (Γ.S (Γ.S x)) = .L :=
    diamond_DW_S_forces_L Γ hx hsx hgx hc1 hd_x hw_s
  have hssg_W : Γ.val (Γ.S (Γ.S (Γ.G x))) = .W := by
    rw [hc1, hc2]; exact G_W_of_L Γ hssx hss_L
  exact ⟨hg_D, hsg_D, hss_L, hssg_W⟩

/-- Theorem 6 (Abstract 3-Diamond min(D) Contraction Trap):
    If x is the root of a commuting 3-diamond patch and NEITHER S(x) NOR S(G(x)) can be D
    (e.g., both are strictly smaller than x = min(D)!), then x CANNOT be D! -/
theorem three_diamond_minD_trap {x : V}
    (hx : Γ.nonterm x) (hsx : Γ.nonterm (Γ.S x)) (hgx : Γ.nonterm (Γ.G x))
    (hsgx : Γ.nonterm (Γ.S (Γ.G x))) (hssx : Γ.nonterm (Γ.S (Γ.S x)))
    (hggx : Γ.nonterm (Γ.G (Γ.G x)))
    (hc1 : Γ.S (Γ.G x) = Γ.G (Γ.S x))
    (hc2 : Γ.S (Γ.G (Γ.S x)) = Γ.G (Γ.S (Γ.S x)))
    (hc3 : Γ.S (Γ.G (Γ.G x)) = Γ.G (Γ.S (Γ.G x)))
    (hd_x : Γ.val x = .D)
    (hs_ne_D : Γ.val (Γ.S x) ≠ .D)
    (hsg_ne_D : Γ.val (Γ.S (Γ.G x)) ≠ .D) : False := by
  have hs_ne_L : Γ.val (Γ.S x) ≠ .L := ((Γ.ax_D x hx).1 hd_x).1
  have hw_s : Γ.val (Γ.S x) = .W := by
    rcases val_cases Γ (Γ.S x) with h | h | h
    · exact h
    · exact absurd h hs_ne_L
    · exact absurd h hs_ne_D
  have hesc := three_diamond_D_escalator Γ hx hsx hgx hsgx hssx hggx hc1 hc2 hc3 hd_x hw_s
  exact hsg_ne_D hesc.2.1

/-- Theorem 7A (Non-Diamond S-Drop Contraction Trap A, for 128k + 41 and 128k + 87):
    If S(S(x)) = S(G(x)) (= y), S(G(S(x))) = G(y), S(G(G(x))) = S(y),
    and neither S(x) nor y can be D, then x CANNOT be D! -/
theorem sdrop_trap_A {x : V}
    (hx : Γ.nonterm x) (hsx : Γ.nonterm (Γ.S x)) (hgx : Γ.nonterm (Γ.G x))
    (hgsx : Γ.nonterm (Γ.G (Γ.S x))) (hggx : Γ.nonterm (Γ.G (Γ.G x)))
    (hy : Γ.nonterm (Γ.S (Γ.S x)))
    (hc1 : Γ.S (Γ.G x) = Γ.S (Γ.S x))
    (hc2 : Γ.S (Γ.G (Γ.S x)) = Γ.G (Γ.S (Γ.S x)))
    (hc3 : Γ.S (Γ.G (Γ.G x)) = Γ.S (Γ.S (Γ.S x)))
    (hd_x : Γ.val x = .D)
    (hs_ne_D : Γ.val (Γ.S x) ≠ .D)
    (hy_ne_D : Γ.val (Γ.S (Γ.S x)) ≠ .D) : False := by
  rcases (Γ.ax_D x hx).1 hd_x with ⟨hs_ne_L, _, hsD | hgD⟩
  · exact hs_ne_D hsD
  · have hw_s : Γ.val (Γ.S x) = .W := by
      rcases val_cases Γ (Γ.S x) with h | h | h
      · exact h
      · exact absurd h hs_ne_L
      · exact absurd h hs_ne_D
    have hy_ne_L : Γ.val (Γ.S (Γ.S x)) ≠ .L := by
      rw [← hc1]; exact ((Γ.ax_D (Γ.G x) hgx).1 hgD).1
    have hw_y : Γ.val (Γ.S (Γ.S x)) = .W := by
      rcases val_cases Γ (Γ.S (Γ.S x)) with h | h | h
      · exact h
      · exact absurd h hy_ne_L
      · exact absurd h hy_ne_D
    have hgs_L : Γ.val (Γ.G (Γ.S x)) = .L :=
      G_L_of_W_S_ne_L Γ hsx hw_s (by rw [hw_y]; decide)
    have hgy_W : Γ.val (Γ.G (Γ.S (Γ.S x))) = .W := by
      rw [← hc2]; exact S_W_of_L Γ hgsx hgs_L
    have hsy_L : Γ.val (Γ.S (Γ.S (Γ.S x))) = .L :=
      S_L_of_W_G_ne_L Γ hy hw_y (by rw [hgy_W]; decide)
    have hsgg_L : Γ.val (Γ.S (Γ.G (Γ.G x))) = .L := by
      rw [hc3]; exact hsy_L
    have hgg_W : Γ.val (Γ.G (Γ.G x)) = .W := W_of_S_L Γ hggx hsgg_L
    have hsg_W : Γ.val (Γ.S (Γ.G x)) = .W := by rw [hc1]; exact hw_y
    have hg_L : Γ.val (Γ.G x) = .L := L_of_WW Γ hgx hsg_W hgg_W
    rw [hgD] at hg_L; exact absurd hg_L (by decide)

/-- Theorem 7B (Non-Diamond S-Drop Contraction Trap B, for 128k + 55 and 128k + 73):
    Symmetric twin where S(G(S(x))) = S(y) and S(G(G(x))) = G(y). -/
theorem sdrop_trap_B {x : V}
    (hx : Γ.nonterm x) (hsx : Γ.nonterm (Γ.S x)) (hgx : Γ.nonterm (Γ.G x))
    (hgsx : Γ.nonterm (Γ.G (Γ.S x))) (hggx : Γ.nonterm (Γ.G (Γ.G x)))
    (hy : Γ.nonterm (Γ.S (Γ.S x)))
    (hc1 : Γ.S (Γ.G x) = Γ.S (Γ.S x))
    (hc2 : Γ.S (Γ.G (Γ.S x)) = Γ.S (Γ.S (Γ.S x)))
    (hc3 : Γ.S (Γ.G (Γ.G x)) = Γ.G (Γ.S (Γ.S x)))
    (hd_x : Γ.val x = .D)
    (hs_ne_D : Γ.val (Γ.S x) ≠ .D)
    (hy_ne_D : Γ.val (Γ.S (Γ.S x)) ≠ .D) : False := by
  rcases (Γ.ax_D x hx).1 hd_x with ⟨hs_ne_L, _, hsD | hgD⟩
  · exact hs_ne_D hsD
  · have hw_s : Γ.val (Γ.S x) = .W := by
      rcases val_cases Γ (Γ.S x) with h | h | h
      · exact h
      · exact absurd h hs_ne_L
      · exact absurd h hs_ne_D
    have hy_ne_L : Γ.val (Γ.S (Γ.S x)) ≠ .L := by
      rw [← hc1]; exact ((Γ.ax_D (Γ.G x) hgx).1 hgD).1
    have hw_y : Γ.val (Γ.S (Γ.S x)) = .W := by
      rcases val_cases Γ (Γ.S (Γ.S x)) with h | h | h
      · exact h
      · exact absurd h hy_ne_L
      · exact absurd h hy_ne_D
    have hgs_L : Γ.val (Γ.G (Γ.S x)) = .L :=
      G_L_of_W_S_ne_L Γ hsx hw_s (by rw [hw_y]; decide)
    have hsy_W : Γ.val (Γ.S (Γ.S (Γ.S x))) = .W := by
      rw [← hc2]; exact S_W_of_L Γ hgsx hgs_L
    have hgy_L : Γ.val (Γ.G (Γ.S (Γ.S x))) = .L :=
      G_L_of_W_S_ne_L Γ hy hw_y (by rw [hsy_W]; decide)
    have hsgg_L : Γ.val (Γ.S (Γ.G (Γ.G x))) = .L := by
      rw [hc3]; exact hgy_L
    have hgg_W : Γ.val (Γ.G (Γ.G x)) = .W := W_of_S_L Γ hggx hsgg_L
    have hsg_W : Γ.val (Γ.S (Γ.G x)) = .W := by rw [hc1]; exact hw_y
    have hg_L : Γ.val (Γ.G x) = .L := L_of_WW Γ hgx hsg_W hgg_W
    rw [hgD] at hg_L; exact absurd hg_L (by decide)

end AbstractTheorems

-- ============================================================================
-- PART II: Concrete Althöfer (S, G) Arithmetic on Nat
-- ============================================================================

def oddPart (n : Nat) : Nat :=
  if h : n = 0 then 0
  else if n % 2 = 0 then oddPart (n / 2)
  else n
termination_by n
decreasing_by omega

theorem oddPart_zero : oddPart 0 = 0 := by
  unfold oddPart; rfl

theorem oddPart_of_odd {n : Nat} (h : n % 2 = 1) : oddPart n = n := by
  unfold oddPart
  have h0 : n ≠ 0 := by omega
  have h1 : ¬(n % 2 = 0) := by omega
  simp [h0, h1]

theorem oddPart_of_even {n : Nat} (hn : n ≠ 0) (he : n % 2 = 0) :
    oddPart n = oddPart (n / 2) := by
  conv => lhs; unfold oddPart
  simp [hn, he]

theorem oddPart_two_mul {m : Nat} (hm : m > 0) : oddPart (2 * m) = oddPart m := by
  have hne : 2 * m ≠ 0 := by omega
  have hev : (2 * m) % 2 = 0 := by omega
  rw [oddPart_of_even hne hev]
  have hdiv : (2 * m) / 2 = m := by omega
  rw [hdiv]

theorem oddPart_four_mul {m : Nat} (hm : m > 0) : oddPart (4 * m) = oddPart m := by
  have h1 : 4 * m = 2 * (2 * m) := by omega
  rw [h1, oddPart_two_mul (by omega), oddPart_two_mul hm]

theorem oddPart_eight_mul {m : Nat} (hm : m > 0) : oddPart (8 * m) = oddPart m := by
  have h1 : 8 * m = 2 * (4 * m) := by omega
  rw [h1, oddPart_two_mul (by omega), oddPart_four_mul hm]

theorem oddPart_sixteen_mul {m : Nat} (hm : m > 0) : oddPart (16 * m) = oddPart m := by
  have h1 : 16 * m = 2 * (8 * m) := by omega
  rw [h1, oddPart_two_mul (by omega), oddPart_eight_mul hm]

theorem oddPart_pow2_mul (a : Nat) {m : Nat} (hm : m > 0) :
    oddPart (2 ^ a * m) = oddPart m := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hrew : 2 ^ (a + 1) * m = 2 * (2 ^ a * m) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
    have hpos : 2 ^ a * m > 0 := Nat.mul_pos (Nat.pow_pos (by omega)) hm
    rw [hrew, oddPart_two_mul hpos, ih]

theorem oddPart_le (n : Nat) : oddPart n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [oddPart_zero]
    · by_cases he : n % 2 = 0
      · rw [oddPart_of_even h0 he]
        have hlt : n / 2 < n := by omega
        have hle := ih (n / 2) hlt
        omega
      · have ho : n % 2 = 1 := by omega
        rw [oddPart_of_odd ho]
        exact Nat.le_refl n

theorem oddPart_odd_of_pos {n : Nat} (hn : n > 0) : oddPart n % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have h0 : n ≠ 0 := by omega
    by_cases he : n % 2 = 0
    · rw [oddPart_of_even h0 he]
      exact ih (n / 2) (by omega) (by omega)
    · have ho : n % 2 = 1 := by omega
      rw [oddPart_of_odd ho]; exact ho

theorem oddPart_not_div3 {n : Nat} (hn : n > 0) (h3 : n % 3 ≠ 0) : oddPart n % 3 ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have h0 : n ≠ 0 := by omega
    by_cases he : n % 2 = 0
    · rw [oddPart_of_even h0 he]
      exact ih (n / 2) (by omega) (by omega) (by omega)
    · have ho : n % 2 = 1 := by omega
      rw [oddPart_of_odd ho]; exact h3

/-- Decomposition: every n > 0 equals 2^a * oddPart n for some a. -/
theorem exists_pow2_mul_oddPart {n : Nat} (hn : n > 0) :
    ∃ a : Nat, n = 2 ^ a * oddPart n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have h0 : n ≠ 0 := by omega
    by_cases he : n % 2 = 0
    · rcases ih (n / 2) (by omega) (by omega) with ⟨a, ha⟩
      refine ⟨a + 1, ?_⟩
      rw [oddPart_of_even h0 he, Nat.pow_succ]
      have hdiv : n = 2 * (n / 2) := by omega
      have hmul : 2 * (2 ^ a * oddPart (n / 2)) = 2 ^ a * 2 * oddPart (n / 2) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ a)]
      rw [← hmul, ← ha, ← hdiv]
    · have ho : n % 2 = 1 := by omega
      exact ⟨0, by rw [oddPart_of_odd ho]; simp⟩

/-- Concrete Althöfer shrinking move S and growing move G on odd natural numbers. -/
def S_alt (n : Nat) : Nat :=
  if n % 4 = 1 then oddPart (3 * n + 1) else oddPart (3 * n - 1)

def G_alt (n : Nat) : Nat :=
  if n % 4 = 1 then (3 * n - 1) / 2 else (3 * n + 1) / 2

theorem S_alt_odd {n : Nat} (hn : n % 2 = 1) : S_alt n % 2 = 1 := by
  unfold S_alt
  split
  · exact oddPart_odd_of_pos (by omega)
  · exact oddPart_odd_of_pos (by omega)

theorem G_alt_odd {n : Nat} (hn : n % 2 = 1) : G_alt n % 2 = 1 := by
  unfold G_alt
  split <;> omega

/-- Universal strict descent of S: S(n) < n for every odd n ≥ 3. -/
theorem S_alt_lt {n : Nat} (hn : n % 2 = 1) (hge : n ≥ 3) : S_alt n < n := by
  unfold S_alt
  split
  · rename_i h1
    have hdiv : 3 * n + 1 = 4 * ((3 * n + 1) / 4) := by omega
    have hpos : (3 * n + 1) / 4 > 0 := by omega
    rw [hdiv, oddPart_four_mul hpos]
    have hle := oddPart_le ((3 * n + 1) / 4)
    omega
  · rename_i h3
    have hdiv : 3 * n - 1 = 4 * ((3 * n - 1) / 4) := by omega
    have hpos : (3 * n - 1) / 4 > 0 := by omega
    rw [hdiv, oddPart_four_mul hpos]
    have hle := oddPart_le ((3 * n - 1) / 4)
    omega

/-- Universal strict growth of G: n < G(n) for every odd n ≥ 3. -/
theorem lt_G_alt {n : Nat} (hn : n % 2 = 1) (hge : n ≥ 3) : n < G_alt n := by
  unfold G_alt
  split <;> omega

/-- Injectivity of G on all odd natural numbers. -/
theorem G_alt_injective {m n : Nat} (hm : m % 2 = 1) (hn : n % 2 = 1)
    (heq : G_alt m = G_alt n) : m = n := by
  unfold G_alt at heq
  split at heq <;> split at heq <;> omega

/-- 3-adic predecessor obstruction: neither S(n) nor G(n) is ever divisible by 3. -/
theorem S_alt_not_div3 {n : Nat} (hn : n % 2 = 1) : S_alt n % 3 ≠ 0 := by
  unfold S_alt
  split
  · exact oddPart_not_div3 (by omega) (by omega)
  · exact oddPart_not_div3 (by omega) (by omega)

theorem G_alt_not_div3 {n : Nat} (hn : n % 2 = 1) : G_alt n % 3 ≠ 0 := by
  unfold G_alt
  split <;> omega

-- Helper evaluation lemmas for exact S_alt and G_alt on affine progressions
theorem eval_S_1 {n m a : Nat} (h4 : n % 4 = 1) (hm : m % 2 = 1) (heq : 3 * n + 1 = 2 ^ a * m) :
    S_alt n = m := by
  unfold S_alt; simp [h4, heq]
  rw [oddPart_pow2_mul a (by omega), oddPart_of_odd hm]

theorem eval_S_3 {n m a : Nat} (h4 : n % 4 = 3) (hm : m % 2 = 1) (heq : 3 * n - 1 = 2 ^ a * m) :
    S_alt n = m := by
  unfold S_alt
  have hne : n % 4 ≠ 1 := by omega
  simp [hne, heq]
  rw [oddPart_pow2_mul a (by omega), oddPart_of_odd hm]

theorem eval_G_1 {n : Nat} (h4 : n % 4 = 1) : G_alt n = (3 * n - 1) / 2 := by
  unfold G_alt; simp [h4]

theorem eval_G_3 {n : Nat} (h4 : n % 4 = 3) : G_alt n = (3 * n + 1) / 2 := by
  unfold G_alt; exact ite_eq_right (fun h => by omega)

-- ============================================================================
-- Exact 4 Infinite Commuting Diamond Families (Sufficiency)
-- ============================================================================

theorem comm_16k1 (k : Nat) : S_alt (G_alt (16 * k + 1)) = G_alt (S_alt (16 * k + 1)) := by
  have hS : S_alt (16 * k + 1) = 12 * k + 1 :=
    eval_S_1 (a := 2) (by omega) (by omega) (by omega)
  have hG : G_alt (16 * k + 1) = 24 * k + 1 := by
    rw [eval_G_1 (by omega)]; omega
  have hSG : S_alt (24 * k + 1) = 18 * k + 1 :=
    eval_S_1 (a := 2) (by omega) (by omega) (by omega)
  have hGS : G_alt (12 * k + 1) = 18 * k + 1 := by
    rw [eval_G_1 (by omega)]; omega
  rw [hG, hS, hSG, hGS]

theorem comm_16k15 (k : Nat) : S_alt (G_alt (16 * k + 15)) = G_alt (S_alt (16 * k + 15)) := by
  have hS : S_alt (16 * k + 15) = 12 * k + 11 :=
    eval_S_3 (a := 2) (by omega) (by omega) (by omega)
  have hG : G_alt (16 * k + 15) = 24 * k + 23 := by
    rw [eval_G_3 (by omega)]; omega
  have hSG : S_alt (24 * k + 23) = 18 * k + 17 :=
    eval_S_3 (a := 2) (by omega) (by omega) (by omega)
  have hGS : G_alt (12 * k + 11) = 18 * k + 17 := by
    rw [eval_G_3 (by omega)]; omega
  rw [hG, hS, hSG, hGS]

theorem comm_32k13 (k : Nat) : S_alt (G_alt (32 * k + 13)) = G_alt (S_alt (32 * k + 13)) := by
  have hS : S_alt (32 * k + 13) = 12 * k + 5 :=
    eval_S_1 (a := 3) (by omega) (by omega) (by omega)
  have hG : G_alt (32 * k + 13) = 48 * k + 19 := by
    rw [eval_G_1 (by omega)]; omega
  have hSG : S_alt (48 * k + 19) = 18 * k + 7 :=
    eval_S_3 (a := 3) (by omega) (by omega) (by omega)
  have hGS : G_alt (12 * k + 5) = 18 * k + 7 := by
    rw [eval_G_1 (by omega)]; omega
  rw [hG, hS, hSG, hGS]

theorem comm_32k19 (k : Nat) : S_alt (G_alt (32 * k + 19)) = G_alt (S_alt (32 * k + 19)) := by
  have hS : S_alt (32 * k + 19) = 12 * k + 7 :=
    eval_S_3 (a := 3) (by omega) (by omega) (by omega)
  have hG : G_alt (32 * k + 19) = 48 * k + 29 := by
    rw [eval_G_3 (by omega)]; omega
  have hSG : S_alt (48 * k + 29) = 18 * k + 11 :=
    eval_S_1 (a := 3) (by omega) (by omega) (by omega)
  have hGS : G_alt (12 * k + 7) = 18 * k + 11 := by
    rw [eval_G_3 (by omega)]; omega
  rw [hG, hS, hSG, hGS]

-- ============================================================================
-- Exact Commuting Classification (Necessity & Global Iff Theorem!)
-- ============================================================================

private theorem pow2_ge_four_of_ge2 {a : Nat} (ha : a ≥ 2) : 2 ^ a ≥ 4 := by
  have h : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
  omega

private theorem pow2_div_le {a b : Nat} (h : b ≥ a + 2) : 4 * 2 ^ a ≤ 2 ^ b := by
  have h1 : 2 ^ (a + 2) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h
  have h2 : 2 ^ (a + 2) = 4 * 2 ^ a := by
    rw [Nat.pow_add]; omega
  omega

private theorem pow2_lt_two_mul {a b : Nat} (h : b ≤ a) : 2 * 2 ^ b ≤ 2 ^ (a + 1) := by
  have h1 : 2 ^ (b + 1) ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ (b + 1) = 2 * 2 ^ b := by
    rw [Nat.pow_succ]; omega
  omega

private theorem pow2_eq_of_eq {a : Nat} (h : 2 ^ a = 4) : a = 2 := by
  match a with
  | 0 => simp at h
  | 1 => simp at h
  | 2 => rfl
  | a + 3 =>
    have : 2 ^ (a + 3) ≥ 8 := by
      have := Nat.pow_le_pow_right (by omega : 2 > 0) (by omega : 3 ≤ a + 3)
      omega
    omega

private theorem pow2_eq_eight {a : Nat} (h : 2 ^ a = 8) : a = 3 := by
  match a with
  | 0 => simp at h
  | 1 => simp at h
  | 2 => simp at h
  | 3 => rfl
  | a + 4 =>
    have : 2 ^ (a + 4) ≥ 16 := by
      have := Nat.pow_le_pow_right (by omega : 2 > 0) (by omega : 4 ≤ a + 4)
      omega
    omega

/-- Helper: If 2^b * sg = 9*n + c1 and 2^(a+1) * gs = 9*n + c2 with sg = gs, a ≥ 2,
    s ≥ 3, 3*n ± 1 = 2^a * s, and |c1| ≤ 5, then b = a + 1. -/
private theorem comm_exponents_eq {n s gs a b : Nat}
    (hs : s ≥ 3) (ha : a ≥ 2)
    (hsn_lo : 3 * n + 1 ≥ 2 ^ a * s) (hsn_hi : 3 * n ≤ 2 ^ a * s + 1)
    (hsg_lo : 2 ^ b * gs + 5 ≥ 9 * n) (hsg_hi : 2 ^ b * gs ≤ 9 * n + 5)
    (hgs_lo : 2 ^ (a + 1) * gs + 2 ^ a + 3 ≥ 9 * n)
    (hgs_hi : 2 ^ (a + 1) * gs ≤ 9 * n + 2 ^ a + 3) :
    b = a + 1 := by
  have h2a_ge4 : 2 ^ a ≥ 4 := pow2_ge_four_of_ge2 ha
  have h2a1 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ]; omega
  -- First rule out b ≥ a + 2:
  by_cases hgt : b ≥ a + 2
  · have h4 : 4 * 2 ^ a ≤ 2 ^ b := pow2_div_le hgt
    have hmul : 4 * 2 ^ a * gs ≤ 2 ^ b * gs := Nat.mul_le_mul_right gs h4
    have h4eq : 4 * 2 ^ a * gs = 2 * (2 ^ (a + 1) * gs) := by
      rw [h2a1, ← Nat.mul_assoc, ← Nat.mul_assoc]
    have h9n_lo : 9 * n + 3 ≥ 3 * (2 ^ a * s) := by omega
    have h3s : 3 * (2 ^ a * s) ≥ 9 * 2 ^ a := by
      have := Nat.mul_le_mul_left (2 ^ a) hs
      omega
    omega
  · -- Next rule out b ≤ a:
    by_cases hlt : b ≤ a
    · have h2b : 2 * 2 ^ b ≤ 2 ^ (a + 1) := pow2_lt_two_mul hlt
      have hmul : 2 * (2 ^ b * gs) ≤ 2 ^ (a + 1) * gs := by
        have h1 := Nat.mul_le_mul_right gs h2b
        rw [Nat.mul_assoc] at h1
        exact h1
      have h9n_lo : 9 * n + 3 ≥ 3 * (2 ^ a * s) := by omega
      have h3s : 3 * (2 ^ a * s) ≥ 9 * 2 ^ a := by
        have := Nat.mul_le_mul_left (2 ^ a) hs
        omega
      omega
    · omega

/-- Theorem 8 (Exact Commuting Set Classification over all odd n ≥ 3 with S(n) ≥ 3):
    S(G(n)) = G(S(n)) holds IF AND ONLY IF n ≡ 1, 15 (mod 16) or n ≡ 13, 19 (mod 32). -/
theorem exact_commuting_iff {n : Nat} (hn : n % 2 = 1) (hge : n ≥ 3) (hS3 : S_alt n ≥ 3) :
    S_alt (G_alt n) = G_alt (S_alt n) ↔
      (n % 16 = 1 ∨ n % 16 = 15 ∨ n % 32 = 13 ∨ n % 32 = 19) := by
  constructor
  · intro hcomm
    -- Case split on n % 4 ∈ {1, 3}
    by_cases h4 : n % 4 = 1
    · -- n ≡ 1 (mod 4): S(n) = oddPart(3n+1), G(n) = (3n-1)/2
      have hS_def : S_alt n = oddPart (3 * n + 1) := by unfold S_alt; simp [h4]
      have hG_def : G_alt n = (3 * n - 1) / 2 := eval_G_1 h4
      rcases exists_pow2_mul_oddPart (n := 3 * n + 1) (by omega) with ⟨a, ha_eq⟩
      rw [← hS_def] at ha_eq
      have ha_ge2 : a ≥ 2 := by
        have h4d : (3 * n + 1) % 4 = 0 := by omega
        match a with
        | 0 => simp at ha_eq; have := S_alt_odd hn; omega
        | 1 => simp at ha_eq; have := S_alt_odd hn; omega
        | a + 2 => omega
      let s := S_alt n
      let g := G_alt n
      have ha_s : 3 * n + 1 = 2 ^ a * s := ha_eq
      have hg_odd : g % 2 = 1 := G_alt_odd hn
      have hs_odd : s % 2 = 1 := S_alt_odd hn
      have h2g : 2 * g = 3 * n - 1 := by omega
      -- Express 2 * (3g ± 1) in terms of 9n:
      -- If g % 4 = 1: 3g + 1 = (9n - 1)/2, so 2*(3g+1) = 9n - 1
      -- If g % 4 = 3: 3g - 1 = (9n - 5)/2, so 2*(3g-1) = 9n - 5
      -- Express 2^(a+1) * G(s) in terms of 9n:
      -- If s % 4 = 1: 2*G(s) = 3s - 1 => 2^(a+1)*G(s) = 3*(2^a*s) - 2^a = 9n + 3 - 2^a
      -- If s % 4 = 3: 2*G(s) = 3s + 1 => 2^(a+1)*G(s) = 3*(2^a*s) + 2^a = 9n + 3 + 2^a
      have h2a1 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ]; omega
      by_cases hg4 : g % 4 = 1
      · have hSG_def : S_alt g = oddPart (3 * g + 1) := by unfold S_alt; simp [hg4]
        rcases exists_pow2_mul_oddPart (n := 3 * g + 1) (by omega) with ⟨b0, hb0⟩
        rw [← hSG_def, hcomm] at hb0
        have h2b : 2 ^ (b0 + 1) * G_alt s = 9 * n - 1 := by
          have : 2 ^ (b0 + 1) = 2 * 2 ^ b0 := by rw [Nat.pow_succ]; omega
          rw [this, Nat.mul_assoc, ← hb0]; omega
        by_cases hs4 : s % 4 = 1
        · have hgs_eq : 2 ^ (a + 1) * G_alt s + 2 ^ a = 9 * n + 3 := by
            have hGs : 2 * G_alt s = 3 * s - 1 := by rw [eval_G_1 hs4]; omega
            have h1 : 2 ^ (a + 1) * G_alt s = 2 ^ a * (2 * G_alt s) := by
              rw [h2a1, Nat.mul_comm 2 (2 ^ a), Nat.mul_assoc]
            rw [h1, hGs]
            have h2 : 2 ^ a * (3 * s - 1) + 2 ^ a = 2 ^ a * (3 * s - 1 + 1) := by
              rw [Nat.mul_add]; simp
            rw [h2]
            have h3 : 3 * s - 1 + 1 = 3 * s := by omega
            rw [h3, Nat.mul_left_comm, ← ha_eq]; omega
          have hb_eq : b0 + 1 = a + 1 :=
            comm_exponents_eq (n := n) (s := s) (gs := G_alt s) (a := a) (b := b0 + 1)
              hS3 ha_ge2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [hb_eq] at h2b
          have h2a_eq4 : 2 ^ a = 4 := by omega
          have ha2 : a = 2 := pow2_eq_of_eq h2a_eq4
          subst ha2
          -- 3n + 1 = 4*s with s % 4 = 1 => 3n + 1 ≡ 4 (mod 16) => n % 16 = 1!
          omega
        · have hs4' : s % 4 = 3 := by omega
          have hgs_eq : 2 ^ (a + 1) * G_alt s = 9 * n + 3 + 2 ^ a := by
            have hGs : 2 * G_alt s = 3 * s + 1 := by rw [eval_G_3 hs4']; omega
            calc 2 ^ (a + 1) * G_alt s
                = 2 ^ a * (2 * G_alt s) := by rw [h2a1, Nat.mul_comm 2 (2 ^ a), Nat.mul_assoc]
              _ = 2 ^ a * (3 * s + 1) := by rw [hGs]
              _ = 3 * (2 ^ a * s) + 2 ^ a := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
              _ = 9 * n + 3 + 2 ^ a := by rw [← ha_eq]; omega
          have hb_eq : b0 + 1 = a + 1 :=
            comm_exponents_eq (n := n) (s := s) (gs := G_alt s) (a := a) (b := b0 + 1)
              hS3 ha_ge2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [hb_eq] at h2b
          have h2a_ge4 := pow2_ge_four_of_ge2 ha_ge2
          omega
      · have hg4' : g % 4 = 3 := by omega
        have hSG_def : S_alt g = oddPart (3 * g - 1) := by unfold S_alt; simp [hg4]
        rcases exists_pow2_mul_oddPart (n := 3 * g - 1) (by omega) with ⟨b0, hb0⟩
        rw [← hSG_def, hcomm] at hb0
        have h2b : 2 ^ (b0 + 1) * G_alt s = 9 * n - 5 := by
          have : 2 ^ (b0 + 1) = 2 * 2 ^ b0 := by rw [Nat.pow_succ]; omega
          rw [this, Nat.mul_assoc, ← hb0]; omega
        by_cases hs4 : s % 4 = 1
        · have hgs_eq : 2 ^ (a + 1) * G_alt s + 2 ^ a = 9 * n + 3 := by
            have hGs : 2 * G_alt s = 3 * s - 1 := by rw [eval_G_1 hs4]; omega
            have h1 : 2 ^ (a + 1) * G_alt s = 2 ^ a * (2 * G_alt s) := by
              rw [h2a1, Nat.mul_comm 2 (2 ^ a), Nat.mul_assoc]
            rw [h1, hGs]
            have h2 : 2 ^ a * (3 * s - 1) + 2 ^ a = 2 ^ a * (3 * s - 1 + 1) := by
              rw [Nat.mul_add]; simp
            rw [h2]
            have h3 : 3 * s - 1 + 1 = 3 * s := by omega
            rw [h3, Nat.mul_left_comm, ← ha_eq]; omega
          have hb_eq : b0 + 1 = a + 1 :=
            comm_exponents_eq (n := n) (s := s) (gs := G_alt s) (a := a) (b := b0 + 1)
              hS3 ha_ge2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [hb_eq] at h2b
          have h2a_eq8 : 2 ^ a = 8 := by omega
          have ha3 : a = 3 := pow2_eq_eight h2a_eq8
          subst ha3
          -- 3n + 1 = 8*s with s % 4 = 1 => 3n + 1 ≡ 8 (mod 32) => n % 32 = 13!
          omega
        · have hs4' : s % 4 = 3 := by omega
          have hgs_eq : 2 ^ (a + 1) * G_alt s = 9 * n + 3 + 2 ^ a := by
            have hGs : 2 * G_alt s = 3 * s + 1 := by rw [eval_G_3 hs4']; omega
            have h1 : 2 ^ (a + 1) * G_alt s = 2 ^ a * (2 * G_alt s) := by
              rw [h2a1, Nat.mul_comm 2 (2 ^ a), Nat.mul_assoc]
            rw [h1, hGs, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, ← ha_eq]; omega
          have hb_eq : b0 + 1 = a + 1 :=
            comm_exponents_eq (n := n) (s := s) (gs := G_alt s) (a := a) (b := b0 + 1)
              hS3 ha_ge2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [hb_eq] at h2b
          have h2a_ge4 := pow2_ge_four_of_ge2 ha_ge2
          omega
    · -- n ≡ 3 (mod 4): S(n) = oddPart(3n-1), G(n) = (3n+1)/2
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
      let s := S_alt n
      let g := G_alt n
      have ha_s : 3 * n - 1 = 2 ^ a * s := ha_eq
      have hg_odd : g % 2 = 1 := G_alt_odd hn
      have hs_odd : s % 2 = 1 := S_alt_odd hn
      have h2g : 2 * g = 3 * n + 1 := by omega
      have h2a1 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ]; omega
      by_cases hg4 : g % 4 = 1
      · have hSG_def : S_alt g = oddPart (3 * g + 1) := by unfold S_alt; simp [hg4]
        rcases exists_pow2_mul_oddPart (n := 3 * g + 1) (by omega) with ⟨b0, hb0⟩
        rw [← hSG_def, hcomm] at hb0
        have h2b : 2 ^ (b0 + 1) * G_alt s = 9 * n + 5 := by
          have : 2 ^ (b0 + 1) = 2 * 2 ^ b0 := by rw [Nat.pow_succ]; omega
          rw [this, Nat.mul_assoc, ← hb0]; omega
        by_cases hs4 : s % 4 = 1
        · have hgs_eq : 2 ^ (a + 1) * G_alt s + 2 ^ a + 3 = 9 * n := by
            have hGs : 2 * G_alt s = 3 * s - 1 := by rw [eval_G_1 hs4]; omega
            have h1 : 2 ^ (a + 1) * G_alt s = 2 ^ a * (2 * G_alt s) := by
              rw [h2a1, Nat.mul_comm 2 (2 ^ a), Nat.mul_assoc]
            rw [h1, hGs]
            have h2 : 2 ^ a * (3 * s - 1) + 2 ^ a = 2 ^ a * (3 * s - 1 + 1) := by
              rw [Nat.mul_add]; simp
            have h3 : 3 * s - 1 + 1 = 3 * s := by omega
            have h4e : 2 ^ a * (3 * s) = 3 * (2 ^ a * s) := Nat.mul_left_comm _ _ _
            rw [h2, h3, h4e, ← ha_eq]; omega
          have hb_eq : b0 + 1 = a + 1 :=
            comm_exponents_eq (n := n) (s := s) (gs := G_alt s) (a := a) (b := b0 + 1)
              hS3 ha_ge2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [hb_eq] at h2b
          have h2a_ge4 := pow2_ge_four_of_ge2 ha_ge2
          omega
        · have hs4' : s % 4 = 3 := by omega
          have hgs_eq : 2 ^ (a + 1) * G_alt s + 3 = 9 * n + 2 ^ a := by
            have hGs : 2 * G_alt s = 3 * s + 1 := by rw [eval_G_3 hs4']; omega
            have h1 : 2 ^ (a + 1) * G_alt s = 2 ^ a * (2 * G_alt s) := by
              rw [h2a1, Nat.mul_comm 2 (2 ^ a), Nat.mul_assoc]
            rw [h1, hGs, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, ← ha_eq]; omega
          have hb_eq : b0 + 1 = a + 1 :=
            comm_exponents_eq (n := n) (s := s) (gs := G_alt s) (a := a) (b := b0 + 1)
              hS3 ha_ge2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [hb_eq] at h2b
          have h2a_eq8 : 2 ^ a = 8 := by omega
          have ha3 : a = 3 := pow2_eq_eight h2a_eq8
          subst ha3
          -- 3n - 1 = 8*s with s % 4 = 3 => 3n - 1 ≡ 24 (mod 32) => n % 32 = 19!
          omega
      · have hg4' : g % 4 = 3 := by omega
        have hSG_def : S_alt g = oddPart (3 * g - 1) := by unfold S_alt; simp [hg4]
        rcases exists_pow2_mul_oddPart (n := 3 * g - 1) (by omega) with ⟨b0, hb0⟩
        rw [← hSG_def, hcomm] at hb0
        have h2b : 2 ^ (b0 + 1) * G_alt s = 9 * n + 1 := by
          have : 2 ^ (b0 + 1) = 2 * 2 ^ b0 := by rw [Nat.pow_succ]; omega
          rw [this, Nat.mul_assoc, ← hb0]; omega
        by_cases hs4 : s % 4 = 1
        · have hgs_eq : 2 ^ (a + 1) * G_alt s + 2 ^ a + 3 = 9 * n := by
            have hGs : 2 * G_alt s = 3 * s - 1 := by rw [eval_G_1 hs4]; omega
            have h1 : 2 ^ (a + 1) * G_alt s = 2 ^ a * (2 * G_alt s) := by
              rw [h2a1, Nat.mul_comm 2 (2 ^ a), Nat.mul_assoc]
            rw [h1, hGs]
            have h2 : 2 ^ a * (3 * s - 1) + 2 ^ a = 2 ^ a * (3 * s - 1 + 1) := by
              rw [Nat.mul_add]; simp
            have h3 : 3 * s - 1 + 1 = 3 * s := by omega
            have h4e : 2 ^ a * (3 * s) = 3 * (2 ^ a * s) := Nat.mul_left_comm _ _ _
            rw [h2, h3, h4e, ← ha_eq]; omega
          have hb_eq : b0 + 1 = a + 1 :=
            comm_exponents_eq (n := n) (s := s) (gs := G_alt s) (a := a) (b := b0 + 1)
              hS3 ha_ge2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [hb_eq] at h2b
          have h2a_ge4 := pow2_ge_four_of_ge2 ha_ge2
          omega
        · have hs4' : s % 4 = 3 := by omega
          have hgs_eq : 2 ^ (a + 1) * G_alt s + 3 = 9 * n + 2 ^ a := by
            have hGs : 2 * G_alt s = 3 * s + 1 := by rw [eval_G_3 hs4']; omega
            have h1 : 2 ^ (a + 1) * G_alt s = 2 ^ a * (2 * G_alt s) := by
              rw [h2a1, Nat.mul_comm 2 (2 ^ a), Nat.mul_assoc]
            rw [h1, hGs, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, ← ha_eq]; omega
          have hb_eq : b0 + 1 = a + 1 :=
            comm_exponents_eq (n := n) (s := s) (gs := G_alt s) (a := a) (b := b0 + 1)
              hS3 ha_ge2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [hb_eq] at h2b
          have h2a_eq4 : 2 ^ a = 4 := by omega
          have ha2 : a = 2 := pow2_eq_of_eq h2a_eq4
          subst ha2
          -- 3n - 1 = 4*s with s % 4 = 3 => 3n - 1 ≡ 12 (mod 16) => n % 16 = 15!
          omega
  · intro hmod
    rcases hmod with h | h | h | h
    · have hk : n = 16 * (n / 16) + 1 := by omega
      rw [hk]; exact comm_16k1 (n / 16)
    · have hk : n = 16 * (n / 16) + 15 := by omega
      rw [hk]; exact comm_16k15 (n / 16)
    · have hk : n = 32 * (n / 32) + 13 := by omega
      rw [hk]; exact comm_32k13 (n / 32)
    · have hk : n = 32 * (n / 32) + 19 := by omega
      rw [hk]; exact comm_32k19 (n / 32)

-- ============================================================================
-- PART III: Concrete Althöfer Game & Universal min(D) Exclusion Theorems!
-- ============================================================================

/-- Any valid Zermelo assignment on odd Nat ≥ 1 for the Althöfer (S_alt, G_alt) game. -/
structure AlthoferModel where
  val : Nat → Outcome
  val_one : val 1 = .L
  ax_W : ∀ n, n % 2 = 1 → n ≥ 3 → (val n = .W ↔ val (S_alt n) = .L ∨ val (G_alt n) = .L)
  ax_L : ∀ n, n % 2 = 1 → n ≥ 3 → (val n = .L ↔ val (S_alt n) = .W ∧ val (G_alt n) = .W)
  ax_D : ∀ n, n % 2 = 1 → n ≥ 3 →
    (val n = .D ↔ val (S_alt n) ≠ .L ∧ val (G_alt n) ≠ .L ∧
      (val (S_alt n) = .D ∨ val (G_alt n) = .D))

def AlthoferModel.toGame (M : AlthoferModel) : TwoMoveGame Nat where
  S := S_alt
  G := G_alt
  val := M.val
  nonterm := fun n => n % 2 = 1 ∧ n ≥ 3
  ax_W := fun n ⟨h1, h3⟩ => M.ax_W n h1 h3
  ax_L := fun n ⟨h1, h3⟩ => M.ax_L n h1 h3
  ax_D := fun n ⟨h1, h3⟩ => M.ax_D n h1 h3

def isMinD (M : AlthoferModel) (n : Nat) : Prop :=
  M.val n = .D ∧ ∀ m, m % 2 = 1 → m < n → M.val m ≠ .D

/-- Theorem 9 (Universal Exclusion: 128k + 41 can NEVER be min(D) for any k ≥ 0). -/
theorem not_minD_128k41 (M : AlthoferModel) (k : Nat) : ¬ isMinD M (128 * k + 41) := by
  intro ⟨hd, hmin⟩
  let n := 128 * k + 41
  have hS  : S_alt n = 96 * k + 31 := eval_S_1 (a := 2) (by omega) (by omega) (by omega)
  have hG  : G_alt n = 192 * k + 61 := by rw [eval_G_1 (by omega)]; omega
  have hSS : S_alt (96 * k + 31) = 72 * k + 23 := eval_S_3 (a := 2) (by omega) (by omega) (by omega)
  have hSG : S_alt (192 * k + 61) = 72 * k + 23 := eval_S_1 (a := 3) (by omega) (by omega) (by omega)
  have hGS : G_alt (96 * k + 31) = 144 * k + 47 := by rw [eval_G_3 (by omega)]; omega
  have hGG : G_alt (192 * k + 61) = 288 * k + 91 := by rw [eval_G_1 (by omega)]; omega
  have hSGS : S_alt (144 * k + 47) = 108 * k + 35 := eval_S_3 (a := 2) (by omega) (by omega) (by omega)
  have hGy  : G_alt (72 * k + 23) = 108 * k + 35 := by rw [eval_G_3 (by omega)]; omega
  have hSGG : S_alt (288 * k + 91) = 54 * k + 17 := eval_S_3 (a := 4) (by omega) (by omega) (by omega)
  have hSy  : S_alt (72 * k + 23) = 54 * k + 17 := eval_S_3 (a := 2) (by omega) (by omega) (by omega)
  exact sdrop_trap_A M.toGame (x := n)
    ⟨by omega, by omega⟩
    (by simp [AlthoferModel.toGame, hS]; omega)
    (by simp [AlthoferModel.toGame, hG]; omega)
    (by simp [AlthoferModel.toGame, hS, hGS]; omega)
    (by simp [AlthoferModel.toGame, hG, hGG]; omega)
    (by simp [AlthoferModel.toGame, hS, hSS]; omega)
    (by simp [AlthoferModel.toGame, hG, hS, hSG, hSS])
    (by simp [AlthoferModel.toGame, hS, hGS, hSGS, hSS, hGy])
    (by simp [AlthoferModel.toGame, hG, hGG, hSGG, hS, hSS, hSy])
    hd
    (by simp [AlthoferModel.toGame, hS]; exact hmin (96 * k + 31) (by omega) (by omega))
    (by simp [AlthoferModel.toGame, hS, hSS]; exact hmin (72 * k + 23) (by omega) (by omega))

/-- Theorem 10 (Universal Exclusion: 128k + 55 can NEVER be min(D) for any k ≥ 0). -/
theorem not_minD_128k55 (M : AlthoferModel) (k : Nat) : ¬ isMinD M (128 * k + 55) := by
  intro ⟨hd, hmin⟩
  let n := 128 * k + 55
  have hS  : S_alt n = 96 * k + 41 := eval_S_3 (a := 2) (by omega) (by omega) (by omega)
  have hG  : G_alt n = 192 * k + 83 := by rw [eval_G_3 (by omega)]; omega
  have hSS : S_alt (96 * k + 41) = 72 * k + 31 := eval_S_1 (a := 2) (by omega) (by omega) (by omega)
  have hSG : S_alt (192 * k + 83) = 72 * k + 31 := eval_S_3 (a := 3) (by omega) (by omega) (by omega)
  have hGS : G_alt (96 * k + 41) = 144 * k + 61 := by rw [eval_G_1 (by omega)]; omega
  have hGG : G_alt (192 * k + 83) = 288 * k + 125 := by rw [eval_G_3 (by omega)]; omega
  have hSGS : S_alt (144 * k + 61) = 54 * k + 23 := eval_S_1 (a := 3) (by omega) (by omega) (by omega)
  have hSy  : S_alt (72 * k + 31) = 54 * k + 23 := eval_S_3 (a := 2) (by omega) (by omega) (by omega)
  have hSGG : S_alt (288 * k + 125) = 108 * k + 47 := eval_S_1 (a := 3) (by omega) (by omega) (by omega)
  have hGy  : G_alt (72 * k + 31) = 108 * k + 47 := by rw [eval_G_3 (by omega)]; omega
  exact sdrop_trap_B M.toGame (x := n)
    ⟨by omega, by omega⟩
    (by simp [AlthoferModel.toGame, hS]; omega)
    (by simp [AlthoferModel.toGame, hG]; omega)
    (by simp [AlthoferModel.toGame, hS, hGS]; omega)
    (by simp [AlthoferModel.toGame, hG, hGG]; omega)
    (by simp [AlthoferModel.toGame, hS, hSS]; omega)
    (by simp [AlthoferModel.toGame, hG, hS, hSG, hSS])
    (by simp [AlthoferModel.toGame, hS, hGS, hSGS, hSS, hSy])
    (by simp [AlthoferModel.toGame, hG, hGG, hSGG, hS, hSS, hGy])
    hd
    (by simp [AlthoferModel.toGame, hS]; exact hmin (96 * k + 41) (by omega) (by omega))
    (by simp [AlthoferModel.toGame, hS, hSS]; exact hmin (72 * k + 31) (by omega) (by omega))

/-- Theorem 11 (Universal Exclusion: 128k + 73 can NEVER be min(D) for any k ≥ 0). -/
theorem not_minD_128k73 (M : AlthoferModel) (k : Nat) : ¬ isMinD M (128 * k + 73) := by
  intro ⟨hd, hmin⟩
  let n := 128 * k + 73
  have hS  : S_alt n = 96 * k + 55 := eval_S_1 (a := 2) (by omega) (by omega) (by omega)
  have hG  : G_alt n = 192 * k + 109 := by rw [eval_G_1 (by omega)]; omega
  have hSS : S_alt (96 * k + 55) = 72 * k + 41 := eval_S_3 (a := 2) (by omega) (by omega) (by omega)
  have hSG : S_alt (192 * k + 109) = 72 * k + 41 := eval_S_1 (a := 3) (by omega) (by omega) (by omega)
  have hGS : G_alt (96 * k + 55) = 144 * k + 83 := by rw [eval_G_3 (by omega)]; omega
  have hGG : G_alt (192 * k + 109) = 288 * k + 163 := by rw [eval_G_1 (by omega)]; omega
  have hSGS : S_alt (144 * k + 83) = 54 * k + 31 := eval_S_3 (a := 3) (by omega) (by omega) (by omega)
  have hSy  : S_alt (72 * k + 41) = 54 * k + 31 := eval_S_1 (a := 2) (by omega) (by omega) (by omega)
  have hSGG : S_alt (288 * k + 163) = 108 * k + 61 := eval_S_3 (a := 3) (by omega) (by omega) (by omega)
  have hGy  : G_alt (72 * k + 41) = 108 * k + 61 := by rw [eval_G_1 (by omega)]; omega
  exact sdrop_trap_B M.toGame (x := n)
    ⟨by omega, by omega⟩
    (by simp [AlthoferModel.toGame, hS]; omega)
    (by simp [AlthoferModel.toGame, hG]; omega)
    (by simp [AlthoferModel.toGame, hS, hGS]; omega)
    (by simp [AlthoferModel.toGame, hG, hGG]; omega)
    (by simp [AlthoferModel.toGame, hS, hSS]; omega)
    (by simp [AlthoferModel.toGame, hG, hS, hSG, hSS])
    (by simp [AlthoferModel.toGame, hS, hGS, hSGS, hSS, hSy])
    (by simp [AlthoferModel.toGame, hG, hGG, hSGG, hS, hSS, hGy])
    hd
    (by simp [AlthoferModel.toGame, hS]; exact hmin (96 * k + 55) (by omega) (by omega))
    (by simp [AlthoferModel.toGame, hS, hSS]; exact hmin (72 * k + 41) (by omega) (by omega))

/-- Theorem 12 (Universal Exclusion: 128k + 87 can NEVER be min(D) for any k ≥ 0). -/
theorem not_minD_128k87 (M : AlthoferModel) (k : Nat) : ¬ isMinD M (128 * k + 87) := by
  intro ⟨hd, hmin⟩
  let n := 128 * k + 87
  have hS  : S_alt n = 96 * k + 65 := eval_S_3 (a := 2) (by omega) (by omega) (by omega)
  have hG  : G_alt n = 192 * k + 131 := by rw [eval_G_3 (by omega)]; omega
  have hSS : S_alt (96 * k + 65) = 72 * k + 49 := eval_S_1 (a := 2) (by omega) (by omega) (by omega)
  have hSG : S_alt (192 * k + 131) = 72 * k + 49 := eval_S_3 (a := 3) (by omega) (by omega) (by omega)
  have hGS : G_alt (96 * k + 65) = 144 * k + 97 := by rw [eval_G_1 (by omega)]; omega
  have hGG : G_alt (192 * k + 131) = 288 * k + 197 := by rw [eval_G_3 (by omega)]; omega
  have hSGS : S_alt (144 * k + 97) = 108 * k + 73 := eval_S_1 (a := 2) (by omega) (by omega) (by omega)
  have hGy  : G_alt (72 * k + 49) = 108 * k + 73 := by rw [eval_G_1 (by omega)]; omega
  have hSGG : S_alt (288 * k + 197) = 54 * k + 37 := eval_S_1 (a := 4) (by omega) (by omega) (by omega)
  have hSy  : S_alt (72 * k + 49) = 54 * k + 37 := eval_S_1 (a := 2) (by omega) (by omega) (by omega)
  exact sdrop_trap_A M.toGame (x := n)
    ⟨by omega, by omega⟩
    (by simp [AlthoferModel.toGame, hS]; omega)
    (by simp [AlthoferModel.toGame, hG]; omega)
    (by simp [AlthoferModel.toGame, hS, hGS]; omega)
    (by simp [AlthoferModel.toGame, hG, hGG]; omega)
    (by simp [AlthoferModel.toGame, hS, hSS]; omega)
    (by simp [AlthoferModel.toGame, hG, hS, hSG, hSS])
    (by simp [AlthoferModel.toGame, hS, hGS, hSGS, hSS, hGy])
    (by simp [AlthoferModel.toGame, hG, hGG, hSGG, hS, hSS, hSy])
    hd
    (by simp [AlthoferModel.toGame, hS]; exact hmin (96 * k + 65) (by omega) (by omega))
    (by simp [AlthoferModel.toGame, hS, hSS]; exact hmin (72 * k + 49) (by omega) (by omega))

/-- Theorem 13 (Universal Depth-3 3-Diamond Exclusion: 256k + 51 can NEVER be min(D) for any k ≥ 0). -/
theorem not_minD_256k51 (M : AlthoferModel) (k : Nat) : ¬ isMinD M (256 * k + 51) := by
  intro ⟨hd, hmin⟩
  let n := 256 * k + 51
  have hS   : S_alt n = 96 * k + 19 := eval_S_3 (a := 3) (by omega) (by omega) (by omega)
  have hG   : G_alt n = 384 * k + 77 := by rw [eval_G_3 (by omega)]; omega
  have hSG  : S_alt (384 * k + 77) = 144 * k + 29 := eval_S_1 (a := 3) (by omega) (by omega) (by omega)
  have hGS  : G_alt (96 * k + 19) = 144 * k + 29 := by rw [eval_G_3 (by omega)]; omega
  have hSS  : S_alt (96 * k + 19) = 36 * k + 7 := eval_S_3 (a := 3) (by omega) (by omega) (by omega)
  have hSSG : S_alt (144 * k + 29) = 54 * k + 11 := eval_S_1 (a := 3) (by omega) (by omega) (by omega)
  have hGSS : G_alt (36 * k + 7) = 54 * k + 11 := by rw [eval_G_3 (by omega)]; omega
  have hGG  : G_alt (384 * k + 77) = 576 * k + 115 := by rw [eval_G_1 (by omega)]; omega
  have hSGG : S_alt (576 * k + 115) = 216 * k + 43 := eval_S_3 (a := 3) (by omega) (by omega) (by omega)
  have hGSG : G_alt (144 * k + 29) = 216 * k + 43 := by rw [eval_G_1 (by omega)]; omega
  exact three_diamond_minD_trap M.toGame (x := n)
    ⟨by omega, by omega⟩
    (by simp [AlthoferModel.toGame, hS]; omega)
    (by simp [AlthoferModel.toGame, hG]; omega)
    (by simp [AlthoferModel.toGame, hG, hSG]; omega)
    (by simp [AlthoferModel.toGame, hS, hSS]; omega)
    (by simp [AlthoferModel.toGame, hG, hGG]; omega)
    (by simp [AlthoferModel.toGame, hG, hS, hSG, hGS])
    (by simp [AlthoferModel.toGame, hS, hGS, hSSG, hSS, hGSS])
    (by simp [AlthoferModel.toGame, hG, hGG, hSGG, hSG, hGSG])
    hd
    (by simp [AlthoferModel.toGame, hS]; exact hmin (96 * k + 19) (by omega) (by omega))
    (by simp [AlthoferModel.toGame, hG, hSG]; exact hmin (144 * k + 29) (by omega) (by omega))

/-- Theorem 14 (Universal Depth-3 3-Diamond Exclusion: 256k + 205 can NEVER be min(D) for any k ≥ 0). -/
theorem not_minD_256k205 (M : AlthoferModel) (k : Nat) : ¬ isMinD M (256 * k + 205) := by
  intro ⟨hd, hmin⟩
  let n := 256 * k + 205
  have hS   : S_alt n = 96 * k + 77 := eval_S_1 (a := 3) (by omega) (by omega) (by omega)
  have hG   : G_alt n = 384 * k + 307 := by rw [eval_G_1 (by omega)]; omega
  have hSG  : S_alt (384 * k + 307) = 144 * k + 115 := eval_S_3 (a := 3) (by omega) (by omega) (by omega)
  have hGS  : G_alt (96 * k + 77) = 144 * k + 115 := by rw [eval_G_1 (by omega)]; omega
  have hSS  : S_alt (96 * k + 77) = 36 * k + 29 := eval_S_1 (a := 3) (by omega) (by omega) (by omega)
  have hSSG : S_alt (144 * k + 115) = 54 * k + 43 := eval_S_3 (a := 3) (by omega) (by omega) (by omega)
  have hGSS : G_alt (36 * k + 29) = 54 * k + 43 := by rw [eval_G_1 (by omega)]; omega
  have hGG  : G_alt (384 * k + 307) = 576 * k + 461 := by rw [eval_G_3 (by omega)]; omega
  have hSGG : S_alt (576 * k + 461) = 216 * k + 173 := eval_S_1 (a := 3) (by omega) (by omega) (by omega)
  have hGSG : G_alt (144 * k + 115) = 216 * k + 173 := by rw [eval_G_3 (by omega)]; omega
  exact three_diamond_minD_trap M.toGame (x := n)
    ⟨by omega, by omega⟩
    (by simp [AlthoferModel.toGame, hS]; omega)
    (by simp [AlthoferModel.toGame, hG]; omega)
    (by simp [AlthoferModel.toGame, hG, hSG]; omega)
    (by simp [AlthoferModel.toGame, hS, hSS]; omega)
    (by simp [AlthoferModel.toGame, hG, hGG]; omega)
    (by simp [AlthoferModel.toGame, hG, hS, hSG, hGS])
    (by simp [AlthoferModel.toGame, hS, hGS, hSSG, hSS, hGSS])
    (by simp [AlthoferModel.toGame, hG, hGG, hSGG, hSG, hGSG])
    hd
    (by simp [AlthoferModel.toGame, hS]; exact hmin (96 * k + 77) (by omega) (by omega))
    (by simp [AlthoferModel.toGame, hG, hSG]; exact hmin (144 * k + 115) (by omega) (by omega))

/-- Concrete 3-Diamond Escalator Families: 64k + 1 and 64k + 63 satisfy all three
    commutation equations (x, S(x), and G(x) all commute), powering the D-Escalator! -/
theorem three_diamond_64k1 (k : Nat) :
    let x := 64 * k + 1
    S_alt (G_alt x) = G_alt (S_alt x) ∧
    S_alt (G_alt (S_alt x)) = G_alt (S_alt (S_alt x)) ∧
    S_alt (G_alt (G_alt x)) = G_alt (S_alt (G_alt x)) := by
  let x := 64 * k + 1
  have hS : S_alt x = 48 * k + 1 := eval_S_1 (a := 2) (by omega) (by omega) (by omega)
  have hG : G_alt x = 96 * k + 1 := by rw [eval_G_1 (by omega)]; omega
  refine ⟨?_, ?_, ?_⟩
  · have : 64 * k + 1 = 16 * (4 * k) + 1 := by omega
    rw [this]; exact comm_16k1 (4 * k)
  · rw [hS]; have : 48 * k + 1 = 16 * (3 * k) + 1 := by omega
    rw [this]; exact comm_16k1 (3 * k)
  · rw [hG]; have : 96 * k + 1 = 16 * (6 * k) + 1 := by omega
    rw [this]; exact comm_16k1 (6 * k)

theorem three_diamond_64k63 (k : Nat) :
    let x := 64 * k + 63
    S_alt (G_alt x) = G_alt (S_alt x) ∧
    S_alt (G_alt (S_alt x)) = G_alt (S_alt (S_alt x)) ∧
    S_alt (G_alt (G_alt x)) = G_alt (S_alt (G_alt x)) := by
  let x := 64 * k + 63
  have hS : S_alt x = 48 * k + 47 := eval_S_3 (a := 2) (by omega) (by omega) (by omega)
  have hG : G_alt x = 96 * k + 95 := by rw [eval_G_3 (by omega)]; omega
  refine ⟨?_, ?_, ?_⟩
  · have : 64 * k + 63 = 16 * (4 * k + 3) + 15 := by omega
    rw [this]; exact comm_16k15 (4 * k + 3)
  · rw [hS]; have : 48 * k + 47 = 16 * (3 * k + 2) + 15 := by omega
    rw [this]; exact comm_16k15 (3 * k + 2)
  · rw [hG]; have : 96 * k + 95 = 16 * (6 * k + 5) + 15 := by omega
    rw [this]; exact comm_16k15 (6 * k + 5)

end AlthoferGame

-- Axiom verification audit
#print axioms AlthoferGame.diamond_WW_forces_L
#print axioms AlthoferGame.three_diamond_srow_rigidity
#print axioms AlthoferGame.three_diamond_D_escalator
#print axioms AlthoferGame.three_diamond_minD_trap
#print axioms AlthoferGame.sdrop_trap_A
#print axioms AlthoferGame.sdrop_trap_B
#print axioms AlthoferGame.S_alt_lt
#print axioms AlthoferGame.G_alt_injective
#print axioms AlthoferGame.S_alt_not_div3
#print axioms AlthoferGame.G_alt_not_div3
#print axioms AlthoferGame.exact_commuting_iff
#print axioms AlthoferGame.three_diamond_64k1
#print axioms AlthoferGame.three_diamond_64k63
#print axioms AlthoferGame.not_minD_128k41
#print axioms AlthoferGame.not_minD_128k55
#print axioms AlthoferGame.not_minD_128k73
#print axioms AlthoferGame.not_minD_128k87
#print axioms AlthoferGame.not_minD_256k51
#print axioms AlthoferGame.not_minD_256k205
