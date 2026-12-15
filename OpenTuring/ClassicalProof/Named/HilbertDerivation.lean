/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Named.Codes
public import OpenTuring.ClassicalProof.Named.Syntax
import OpenTuring.Calculus.SevenHead.Generic.RestrictedImplication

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


/-! Propositional rules shared with the opposite code convention and
arithmetic models. The numeric restriction remains on the primitive axiom. -/

open OpenTuring.Calculus.SevenHead.RestrictedImplication

private def implicationRules : Rules cI (· ≤ ·) (fun p => PLift (CGB2Proof p)) where
  mp major minor := ⟨CGB2Proof.mp major.down minor.down⟩
  row d h a u hle := ⟨CGB2Proof.axA7 a d h u hle⟩
  refl := Nat.le_refl
  boundLeft b h := Nat.le_trans h (left_le_cI _ b)
  boundRight a h := Nat.le_trans h (right_le_cI a _)

/-- The guard on primitive A7 does not restrict its derived instances. -/
theorem gb2_cAxA7_any (a d h u : Nat) : CGB2Proof (cAxA7 a d h u) :=
  (rho8All implicationRules d h a u).down

theorem gb2_cId (a : Nat) : CGB2Proof (cI a a) :=
  (identity implicationRules a).down

theorem gb2_cB (a b c : Nat) : CGB2Proof (cI (cI a b) (cI (cI b c) (cI a c))) :=
  (composition implicationRules a b c).down

theorem gb2_cPeirce (a b : Nat) : CGB2Proof (cI (cI (cI a b) a) a) :=
  (peirce implicationRules a b).down

theorem gb2_cK (a b : Nat) : CGB2Proof (cI a (cI b a)) :=
  (k implicationRules a b).down

theorem gb2_cComp {a b c : Nat} (hab : CGB2Proof (cI a b)) (hbc : CGB2Proof (cI b c)) :
    CGB2Proof (cI a c) :=
  CGB2Proof.mp (CGB2Proof.mp (gb2_cB a b c) hab) hbc

theorem gb2_cSwap (a b c : Nat) : CGB2Proof (cI (cI a (cI b c)) (cI b (cI a c))) :=
  (exchange implicationRules a b c).down

theorem gb2_cB' (a b c : Nat) : CGB2Proof (cI (cI b c) (cI (cI a b) (cI a c))) :=
  CGB2Proof.mp (gb2_cSwap (cI a b) (cI b c) (cI a c)) (gb2_cB a b c)

theorem gb2_cContr (a b : Nat) : CGB2Proof (cI (cI a (cI a b)) (cI a b)) :=
  (contraction implicationRules a b).down

theorem gb2_cS (a b c : Nat) : CGB2Proof (cI (cI a (cI b c)) (cI (cI a b) (cI a c))) :=
  (s implicationRules a b c).down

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
theorem gb2_cDni (x : Nat) : CGB2Proof (cI x (cI (cI x cF) cF)) :=
  (applyPremise implicationRules x cF).down

end OpenTuring.ClassicalProof.Named
