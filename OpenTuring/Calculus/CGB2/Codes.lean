/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OpenTuring.Encoding.Pairing.Cantor

/-! Natural-number syntax and derivability for the C_NEQ + G_B2 calculus. -/

@[expose] public section

namespace OpenTuring.Calculus.CGB2

open OpenTuring.Encoding.Pairing

/-! ## Derivability -/

/-- Implication code, with the consequent in the first Cantor coordinate. -/
def cI (a b : Nat) : Nat := 4 * Cantor.pair b a + 4
def cQ (x a : Nat) : Nat := 4 * Cantor.pair x a + 5
def cM (a b : Nat) : Nat := 4 * Cantor.pair b a + 6
def cE (a b : Nat) : Nat := 4 * Cantor.pair b a + 7
abbrev cF : Nat := 2

def cAxA16 (a d h : Nat) : Nat :=
  cI (cQ h (cI (cI (cQ h a) cF) d)) (cI (cI (cQ h d) cF) a)

def cAxA5' (a d h : Nat) : Nat := cI (cQ d (cQ a h)) (cQ a (cQ d h))

def cAxA2 (d h : Nat) : Nat := cI (cQ h (cE d h)) cF

def cAxA7 (a d h u : Nat) : Nat := cI (cI (cI a u) d) (cI (cI d a) (cI h a))

def cVMQ (a d h : Nat) : Nat := cI (cM d h) (cQ a (cM d h))

def cA34Q (a d h : Nat) : Nat :=
  cI (cI (cQ a (cI (cM a h) (cM a d))) (cI (cQ a (cI (cM h a) (cM d a))) cF)) (cE d h)

def cHB (a h : Nat) : Nat :=
  cQ h (cI a (cI (cQ h (cI a (cM a h))) cF))

def cSubQ (a d h : Nat) : Nat := cQ a (cI (cM h a) (cM d a))

def cHS (a d h : Nat) : Nat :=
  cQ d (cI a (cI (cQ d (cI (cSubQ a d h) (cHB a h))) cF))

def cHP (a d h : Nat) : Nat := cQ h (cI (cHS a d h) (cM a h))

def cCoreQ (a d h : Nat) : Nat := cQ a (cI (cHB a h) (cI (cHP a d h) cF))

def cAxG (a d h : Nat) : Nat :=
  cI (cI (cVMQ a d h) (cI (cA34Q a d h) (cCoreQ a d h))) cF

/-- Hilbert derivability in `C_NEQ + G_B2`. -/
inductive CGB2Proof : Nat → Prop
  | ax0 : CGB2Proof 0
  | axA16 (a d h : Nat) : CGB2Proof (cAxA16 a d h)
  | axA5' (a d h : Nat) : CGB2Proof (cAxA5' a d h)
  | axA2 (d h : Nat) : CGB2Proof (cAxA2 d h)
  | axA7 (a d h u : Nat) (hu : u ≤ d) : CGB2Proof (cAxA7 a d h u)
  | axG (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) : CGB2Proof (cAxG a d h)
  | mp {a b : Nat} : CGB2Proof (cI a b) → CGB2Proof a → CGB2Proof b
  | gen (d : Nat) {a : Nat} : CGB2Proof a → CGB2Proof (cQ d a)

/-- Refutability in `C_NEQ + G_B2`: derivability of halt code `1`. -/
def CGB2Inconsistent : Prop := CGB2Proof 1

/-- info: 'OpenTuring.Calculus.CGB2.CGB2Inconsistent' does not depend on any axioms -/
#guard_msgs in
#print axioms CGB2Inconsistent

end OpenTuring.Calculus.CGB2
