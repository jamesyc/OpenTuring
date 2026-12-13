/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Named.Codes
public import OpenTuring.ClassicalProof.Named.Syntax

/-! The five Hilbert axiom schemes and propositional context rules. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Named

open OpenTuring.Encoding.Pairing

/-- `A16(a, d, h) := ∀h.(¬∀h.a → d) → (¬∀h.d → a)`. -/
def cAxA16 (a d h : Nat) : Nat :=
  cI (cQ h (cI (cI (cQ h a) cF) d)) (cI (cI (cQ h d) cF) a)

/-- `A5'(a, d, h) := ∀d.∀a.h → ∀a.∀d.h`. -/
def cAxA5' (a d h : Nat) : Nat := cI (cQ d (cQ a h)) (cQ a (cQ d h))

/-- `A2(d, h) := ¬∀h. E(d, h)` (`∃ h, d = h`). -/
def cAxA2 (d h : Nat) : Nat := cI (cQ h (cE d h)) cF

/-- `A7(a, d, h, u) := ((a → u) → d) → ((d → a) → (h → a))` (Łukasiewicz). -/
def cAxA7 (a d h u : Nat) : Nat := cI (cI (cI a u) d) (cI (cI d a) (cI h a))

/-- `VM(a, d, h) := M'(d, h) → ∀a. M'(d, h)`. -/
def cVMQ (a d h : Nat) : Nat := cI (cM d h) (cQ a (cM d h))

/-- `A34Q(a, d, h) := ((∀a.(M'(a,h) → M'(a,d))) → ¬∀a.(M'(h,a) → M'(d,a))) → E(d, h)`. -/
def cA34Q (a d h : Nat) : Nat :=
  cI (cI (cQ a (cI (cM a h) (cM a d))) (cI (cQ a (cI (cM h a) (cM d a))) cF)) (cE d h)

/-- Hull witness clause `B := ∀h.(a → ¬∀h.(a → M'(a, h)))`. -/
def cHB (a h : Nat) : Nat := cQ h (cI a (cI (cQ h (cI a (cM a h))) cF))

/-- `Sub := ∀a.(M'(h, a) → M'(d, a))`. -/
def cSubQ (a d h : Nat) : Nat := cQ a (cI (cM h a) (cM d a))

/-- `S := ∀d.(a → ¬∀d.(Sub → B))`. -/
def cHS (a d h : Nat) : Nat := cQ d (cI a (cI (cQ d (cI (cSubQ a d h) (cHB a h))) cF))

/-- `P := ∀h.(S → M'(a, h))`. -/
def cHP (a d h : Nat) : Nat := cQ h (cI (cHS a d h) (cM a h))

/-- `Core := ∀a.(B → ¬P)`. -/
def cCoreQ (a d h : Nat) : Nat := cQ a (cI (cHB a h) (cI (cHP a d h) cF))

/-- Gated hull axiom `G(a, d, h) := ¬(VM → (A34Q → Core))`. -/
def cAxG (a d h : Nat) : Nat := cI (cI (cVMQ a d h) (cI (cA34Q a d h) (cCoreQ a d h))) cF

/-- Exact `C_NEQ + G_B2` Hilbert calculus. -/
inductive CGB2Proof : Nat → Prop
  | ax0 : CGB2Proof 0
  | axA16 (a d h : Nat) : CGB2Proof (cAxA16 a d h)
  | axA5' (a d h : Nat) : CGB2Proof (cAxA5' a d h)
  | axA2 (d h : Nat) : CGB2Proof (cAxA2 d h)
  | axA7 (a d h u : Nat) (hu : u ≤ d) : CGB2Proof (cAxA7 a d h u)
  | axG (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) : CGB2Proof (cAxG a d h)
  | mp {a b : Nat} : CGB2Proof (cI a b) → CGB2Proof a → CGB2Proof b
  | gen (d : Nat) {a : Nat} : CGB2Proof a → CGB2Proof (cQ d a)

/-- Refutability (machine halting target): derivability of the atom `1`. -/
def CGB2Inconsistent : Prop := CGB2Proof 1


-- The 35-step condensed detachment derivation (`gb2_luk1..32` below) encodes
-- Jan Łukasiewicz's (1948) single-axiom propositional proof following
-- Christoph Wernhard & Wolfgang Bibel (2023, *Investigations into Proof Structures*,
-- `arXiv:2304.12827`, `img4/gen_proptable_luk_02.tex`).
private theorem gb2_luk1 (v0 v1 v2 v3 : Nat) (h0 : v1 ≤ v2) :
    CGB2Proof (cI (cI (cI v0 v1) v2) (cI (cI v2 v0) (cI v3 v0))) :=
  CGB2Proof.axA7 v0 v2 v3 v1 h0

private theorem gb2_luk2 (v0 v1 v2 v3 v4 : Nat) (h0 : v3 ≤ v0) :
    CGB2Proof (cI (cI (cI (cI v0 v1) (cI v2 v1)) (cI v1 v3)) (cI v4 (cI v1 v3))) :=
  CGB2Proof.mp (gb2_luk1 (cI v1 v3) v0 (cI (cI v0 v1) (cI v2 v1)) v4
    (Nat.le_trans (left_le_cI v0 v1) (left_le_cI _ _))) (gb2_luk1 v1 v3 v0 v2 h0)

private theorem gb2_luk3 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v2 ≤ v3) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI (cI v3 v1) (cI v4 v1)))
      (cI v5 (cI (cI v3 v1) (cI v4 v1)))) :=
  CGB2Proof.mp (gb2_luk1 (cI (cI v3 v1) (cI v4 v1)) (cI v1 v2) (cI v0 (cI v1 v2)) v5
    (right_le_cI v0 (cI v1 v2))) (gb2_luk2 v3 v1 v4 v2 v0 h0)

private theorem gb2_luk4 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI v0 (cI (cI (cI v1 v2) v1) (cI v3 v1))) :=
  CGB2Proof.mp (gb2_luk3 (cI v1 0) v1 v2 (cI v1 v2) v3 v0 (right_le_cI v1 v2))
    (gb2_luk1 v1 0 (cI v1 v2) v3 (Nat.zero_le _))

private theorem gb2_luk5 (v0 v1 v2 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) v0) (cI v2 v0)) :=
  CGB2Proof.mp (gb2_luk4 0 v0 v1 v2) CGB2Proof.ax0

private theorem gb2_luk6 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI v1 v2)) (cI v3 (cI v1 v2))) :=
  CGB2Proof.mp (gb2_luk1 (cI v1 v2) v1 (cI v0 v1) v3 (right_le_cI v0 v1)) (gb2_luk5 v1 v2 v0)

private theorem gb2_luk7 (v0 v1 v2 v3 v4 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 v1)) (cI v4 (cI v3 v1))) :=
  CGB2Proof.mp (gb2_luk1 (cI v3 v1) (cI v1 v2) (cI v0 (cI v1 v2)) v4
    (right_le_cI v0 (cI v1 v2))) (gb2_luk6 v3 v1 v2 v0)

private theorem gb2_luk8 (v0 v1 v2 v3 v4 v5 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 (cI v2 v4))) (cI v5 (cI v3 (cI v2 v4)))) :=
  CGB2Proof.mp (gb2_luk1 (cI v3 (cI v2 v4)) (cI v1 v2) (cI v0 (cI v1 v2)) v5
    (right_le_cI v0 (cI v1 v2))) (gb2_luk7 v3 v2 v4 v1 v0)

private theorem gb2_luk9 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI v0 (cI (cI (cI v1 v2) v3) (cI v2 v3))) :=
  CGB2Proof.mp (gb2_luk8 (cI v3 0) v1 v2 (cI (cI v1 v2) v3) v3 v0)
    (gb2_luk1 v3 0 (cI v1 v2) v2 (Nat.zero_le _))

private theorem gb2_luk10 (v0 v1 v2 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) v2) (cI v1 v2)) :=
  CGB2Proof.mp (gb2_luk9 0 v0 v1 v2) CGB2Proof.ax0

private theorem gb2_luk11 (v0 v1 v2 : Nat) :
    CGB2Proof (cI v0 (cI (cI v0 v1) (cI v2 v1))) :=
  CGB2Proof.mp (gb2_luk10 (cI v1 0) v0 (cI (cI v0 v1) (cI v2 v1)))
    (gb2_luk1 v1 0 v0 v2 (Nat.zero_le _))

private theorem gb2_luk12 (v0 v1 v2 v3 v4 : Nat) :
    CGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) (cI v3 v2)) v0) (cI v4 v0)) :=
  CGB2Proof.mp (gb2_luk1 v0 v1 (cI (cI (cI v0 v1) v2) (cI v3 v2)) v4
    (Nat.le_trans (Nat.le_trans (right_le_cI v0 v1) (left_le_cI _ _)) (left_le_cI _ _)))
    (gb2_luk11 (cI v0 v1) v2 v3)

private theorem gb2_luk13 (v0 v1 v2 v3 v4 v5 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI (cI (cI v1 v2) v3) (cI v4 v3))) (cI v5 (cI (cI (cI v1 v2) v3)
      (cI v4 v3)))) :=
  CGB2Proof.mp (gb2_luk1 (cI (cI (cI v1 v2) v3) (cI v4 v3)) v1 (cI v0 v1) v5
    (right_le_cI v0 v1)) (gb2_luk12 v1 v2 v3 v4 v0)

private theorem gb2_luk14 (v0 v1 v2 v3 v4 v5 v6 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3))) (cI v5 v1)) (cI v6 (cI v5 v1))) :=
  CGB2Proof.mp (gb2_luk1 (cI v5 v1) (cI (cI (cI v1 v2) v3) (cI v4 v3))
    (cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3))) v6
    (right_le_cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3)))) (gb2_luk13 v5 v1 v2 v3 v4 v0)

private theorem gb2_luk15 (v0 v1 v2 v3 v4 v5 v6 v7 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))))
      (cI v7 (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))))) :=
  CGB2Proof.mp (gb2_luk1 (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))) (cI v1 v2) (cI v0 (cI v1 v2)) v7
    (right_le_cI v0 (cI v1 v2))) (gb2_luk14 v3 v2 v4 v5 v6 v1 v0)

private theorem gb2_luk16 (v0 v1 v2 v3 v4 v5 : Nat) :
    CGB2Proof (cI v0 (cI (cI (cI v1 v2) (cI v3 v4)) (cI (cI (cI v2 v5) v4) (cI v3 v4)))) :=
  CGB2Proof.mp (gb2_luk15 (cI (cI v3 v4) 0) v1 v2 (cI (cI v1 v2) (cI v3 v4)) v5 v4 v3 v0)
    (gb2_luk1 (cI v3 v4) 0 (cI v1 v2) (cI (cI v2 v5) v4) (Nat.zero_le _))

private theorem gb2_luk17 (v0 v1 v2 v3 v4 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI v2 v3)) (cI (cI (cI v1 v4) v3) (cI v2 v3))) :=
  CGB2Proof.mp (gb2_luk16 0 v0 v1 v2 v3 v4) CGB2Proof.ax0

private theorem gb2_luk18 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI v2 v3)) (cI (cI v0 v3) (cI v2 v3))) :=
  CGB2Proof.mp (gb2_luk17 (cI v3 0) v0 (cI v0 v3) (cI v2 v3) v1)
    (gb2_luk1 v3 0 v0 v2 (Nat.zero_le _))

private theorem gb2_luk19 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI v0 (cI v1 v2)) (cI (cI (cI v0 v3) v2) (cI v1 v2))) :=
  CGB2Proof.mp (gb2_luk18 v0 v3 (cI (cI v0 v3) v2) (cI v1 v2)) (gb2_luk11 (cI v0 v3) v2 v1)

private theorem gb2_luk20 (v0 v1 v2 v3 v4 : Nat) (h0 : v1 ≤ v2) :
    CGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) v3) (cI v4 v0)) (cI (cI v2 v0) (cI v4 v0))) :=
  CGB2Proof.mp (gb2_luk19 (cI (cI v0 v1) v2) (cI v2 v0) (cI v4 v0) v3) (gb2_luk1 v0 v1 v2 v4 h0)

private theorem gb2_luk21 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v3 ≤ v0) :
    CGB2Proof (cI (cI (cI (cI v0 v1) (cI v2 v1)) (cI (cI (cI v1 v3) v0) v4))
      (cI v5 (cI (cI (cI v1 v3) v0) v4))) :=
  CGB2Proof.mp (gb2_luk1 (cI (cI (cI v1 v3) v0) v4) (cI v2 v1) (cI (cI v0 v1) (cI v2 v1)) v5
    (right_le_cI (cI v0 v1) (cI v2 v1))) (gb2_luk20 v1 v3 v0 v4 v2 h0)

private theorem gb2_luk22 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v3 ≤ cI v4 v2) (h1 : v5 ≤ v4) :
    CGB2Proof (cI v0 (cI (cI (cI (cI v1 v2) v3) (cI v4 v2)) (cI (cI (cI v2 v5) v4) (cI v1 v2)))) :=
  CGB2Proof.mp (gb2_luk21 (cI v4 v2) (cI v1 v2) (cI (cI v2 v5) v4) v3
    (cI (cI (cI v2 v5) v4) (cI v1 v2)) v0 h0)
    (gb2_luk21 v4 v2 v1 v5 (cI v1 v2) (cI (cI (cI v1 v2) v3) (cI v4 v2)) h1)

private theorem gb2_luk23 (v0 v1 v2 v3 v4 : Nat) (h0 : v2 ≤ cI v3 v1) (h1 : v4 ≤ v3) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI v3 v1)) (cI (cI (cI v1 v4) v3) (cI v0 v1))) :=
  CGB2Proof.mp (gb2_luk22 0 v0 v1 v2 v3 v4 h0 h1) CGB2Proof.ax0

private theorem gb2_luk24 (v0 v1 v2 v3 v4 : Nat) (h0 : v4 ≤ v0) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI v3 v1)) (cI (cI (cI v1 v4) v0) (cI v3 v1))) :=
  CGB2Proof.mp (gb2_luk17 (cI (cI v3 v1) 0) (cI v0 v1) (cI (cI v1 v4) v0) (cI v3 v1) v2)
    (gb2_luk23 v3 v1 0 v0 v4 (Nat.zero_le _) h0)

private theorem gb2_luk25 (v0 v1 v2 v3 : Nat) (h0 : v2 ≤ v3) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) v3) (cI (cI v3 v1) (cI v0 v1))) :=
  CGB2Proof.mp (gb2_luk24 v3 (cI v0 v1) (cI v0 v1) (cI v3 v1) v2 h0) (gb2_luk18 v3 (cI v0 v1) v0 v1)

private theorem gb2_luk26 (v0 v1 : Nat) : CGB2Proof (cI v0 (cI v1 v1)) :=
  CGB2Proof.mp (gb2_luk6 (cI v1 0) v1 v1 v0) (gb2_luk5 v1 0 v1)

theorem gb2_cId (a : Nat) : CGB2Proof (cI a a) :=
  CGB2Proof.mp (gb2_luk26 0 a) CGB2Proof.ax0

private theorem gb2_luk28 (v0 v1 v2 : Nat) (h0 : v1 ≤ v2) :
    CGB2Proof (cI (cI (cI v0 v1) v2) (cI (cI v2 v0) v0)) :=
  CGB2Proof.mp (gb2_luk24 v2 v0 v0 (cI v2 v0) v1 h0) (gb2_cId (cI (cI v2 v0) v0))

private theorem gb2_luk29 (v0 v1 : Nat) : CGB2Proof (cI v0 (cI (cI v0 v1) v1)) :=
  CGB2Proof.mp (gb2_luk10 (cI v1 0) v0 (cI (cI v0 v1) v1)) (gb2_luk28 v1 0 v0 (Nat.zero_le _))

private theorem gb2_luk30 (v0 v1 v2 : Nat) : CGB2Proof (cI (cI v0 v1) (cI (cI (cI v0 v2) v1) v1)) :=
  CGB2Proof.mp (gb2_luk18 v0 v2 (cI (cI v0 v2) v1) v1) (gb2_luk29 (cI v0 v2) v1)

private theorem gb2_luk31 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI (cI (cI v0 v3) v1) v1)) (cI (cI (cI v0 v3) v1) v1)) :=
  CGB2Proof.mp (gb2_luk30 (cI v0 v1) (cI (cI (cI v0 v3) v1) v1) v2) (gb2_luk30 v0 v1 v3)

private theorem gb2_luk32 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) v2) v3) (cI (cI v0 v2) v3)) :=
  CGB2Proof.mp (gb2_luk25 (cI v0 v2) v3 (cI (cI (cI v0 v1) v2) v2)
    (cI (cI (cI v0 v1) v2) v2) (Nat.le_refl _)) (gb2_luk31 v0 v2 v3 v1)

theorem gb2_cB (a b c : Nat) : CGB2Proof (cI (cI a b) (cI (cI b c) (cI a c))) :=
  CGB2Proof.mp (gb2_luk32 a c b (cI (cI b c) (cI a c))) (gb2_luk25 a c b b (Nat.le_refl _))

theorem gb2_cPeirce (a b : Nat) : CGB2Proof (cI (cI (cI a b) a) a) :=
  CGB2Proof.mp (gb2_luk30 a a b) (gb2_cId a)

theorem gb2_cK (a b : Nat) : CGB2Proof (cI a (cI b a)) :=
  CGB2Proof.mp (gb2_luk10 (cI 0 b) a (cI b a)) (gb2_luk10 0 b a)

theorem gb2_cComp {a b c : Nat} (hab : CGB2Proof (cI a b)) (hbc : CGB2Proof (cI b c)) :
    CGB2Proof (cI a c) :=
  CGB2Proof.mp (CGB2Proof.mp (gb2_cB a b c) hab) hbc

theorem gb2_cSwap (a b c : Nat) : CGB2Proof (cI (cI a (cI b c)) (cI b (cI a c))) :=
  gb2_cComp (gb2_cB a (cI b c) c) (CGB2Proof.mp (gb2_cB b (cI (cI b c) c) (cI a c)) (gb2_luk29 b c))

theorem gb2_cB' (a b c : Nat) : CGB2Proof (cI (cI b c) (cI (cI a b) (cI a c))) :=
  CGB2Proof.mp (gb2_cSwap (cI a b) (cI b c) (cI a c)) (gb2_cB a b c)

theorem gb2_cContr (a b : Nat) : CGB2Proof (cI (cI a (cI a b)) (cI a b)) :=
  gb2_cComp (CGB2Proof.mp
    (gb2_cB (cI (cI a b) a) a (cI a b)) (gb2_cPeirce a b)) (gb2_cPeirce (cI a b) a)

theorem gb2_cS (a b c : Nat) : CGB2Proof (cI (cI a (cI b c)) (cI (cI a b) (cI a c))) :=
  gb2_cComp
    (CGB2Proof.mp (gb2_cB' a (cI b c) (cI (cI a b) (cI a c))) (gb2_cB' a b c))
    (gb2_cComp (gb2_cSwap a (cI a b) (cI a c))
      (CGB2Proof.mp (gb2_cB' (cI a b) (cI a (cI a c)) (cI a c)) (gb2_cContr a c)))

/-- Ex falso `cF → x` from `A16` (instantiated at the theorem `T := cF → cF`). -/
theorem gb2_cExFalso (x : Nat) : CGB2Proof (cI cF x) := by
  let T := cI cF cF
  have h1 : CGB2Proof (cI (cI (cQ 0 x) cF) T) := CGB2Proof.mp (gb2_cK T _) (gb2_cId cF)
  have h2 : CGB2Proof (cI (cI (cQ 0 T) cF) x) :=
    CGB2Proof.mp (CGB2Proof.axA16 x T 0) (CGB2Proof.gen 0 h1)
  exact gb2_cComp (gb2_cK cF (cQ 0 T)) h2

theorem gb2_cDne (x : Nat) : CGB2Proof (cI (cI (cI x cF) cF) x) :=
  gb2_cComp (CGB2Proof.mp (gb2_cB' (cI x cF) cF x) (gb2_cExFalso x)) (gb2_cPeirce x cF)

abbrev cGB2ProvL (L : List Nat) (φ : Nat) : Prop := CGB2Proof (cImpList L φ)

theorem cGB2ProvL_of_proof {L : List Nat} {φ : Nat} (h : CGB2Proof φ) : cGB2ProvL L φ := by
  induction L with
  | nil => exact h
  | cons a _ ih => exact CGB2Proof.mp (gb2_cK _ a) ih

theorem cGB2ProvL_head (a : Nat) (L : List Nat) : cGB2ProvL (a :: L) a := by
  induction L with
  | nil => exact gb2_cId a
  | cons b L ih => exact CGB2Proof.mp (gb2_cSwap b a (cImpList L a)) (CGB2Proof.mp (gb2_cK _ b) ih)

theorem cGB2ProvL_tail {a : Nat} {L : List Nat} {φ : Nat} (h : cGB2ProvL L φ) :
    cGB2ProvL (a :: L) φ :=
  CGB2Proof.mp (gb2_cK _ a) h

theorem cGB2ProvL_mem {L : List Nat} {φ : Nat} (h : φ ∈ L) : cGB2ProvL L φ := by
  induction L with
  | nil => cases h
  | cons a L ih =>
    cases h with
    | head => exact cGB2ProvL_head φ L
    | tail _ hmem => exact cGB2ProvL_tail (ih hmem)

private theorem cGB2ImpList_mp (L : List Nat) (a b : Nat) :
    CGB2Proof (cI (cImpList L (cI a b)) (cI (cImpList L a) (cImpList L b))) := by
  induction L with
  | nil => exact gb2_cId (cI a b)
  | cons y L ih =>
    exact gb2_cComp (CGB2Proof.mp (gb2_cB' y _ _) ih) (gb2_cS y (cImpList L a) (cImpList L b))

theorem cGB2ProvL_mp {L : List Nat} {a b : Nat} (h1 : cGB2ProvL L (cI a b)) (h2 : cGB2ProvL L a) :
    cGB2ProvL L b :=
  CGB2Proof.mp (CGB2Proof.mp (cGB2ImpList_mp L a b) h1) h2

private theorem cGB2ImpList_push_in (a : Nat) (L : List Nat) (b : Nat) :
    CGB2Proof (cI (cI a (cImpList L b)) (cImpList L (cI a b))) := by
  induction L with
  | nil => exact gb2_cId (cI a b)
  | cons x L ih => exact gb2_cComp (gb2_cSwap a x (cImpList L b)) (CGB2Proof.mp (gb2_cB' x _ _) ih)

theorem cGB2ProvL_imp_intro {L : List Nat} {a b : Nat} (h : cGB2ProvL (a :: L) b) :
    cGB2ProvL L (cI a b) :=
  CGB2Proof.mp (cGB2ImpList_push_in a L b) h

theorem cGB2ProvL_imp_elim {L : List Nat} {a b : Nat} (h : cGB2ProvL L (cI a b)) :
    cGB2ProvL (a :: L) b :=
  cGB2ProvL_mp (cGB2ProvL_tail h) (cGB2ProvL_head a L)

/-- Double-negation introduction `x → ¬¬x`. -/
theorem gb2_cDni (x : Nat) : CGB2Proof (cI x (cI (cI x cF) cF)) := gb2_luk29 x cF

end OpenTuring.ClassicalProof.Named
