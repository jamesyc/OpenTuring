/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OpenTuring.Calculus.CGB2.Codes
public import OpenTuring.Calculus.CGB2.Interpreter

/-! Executable natural-number operations and decoding laws for CGB2. -/

@[expose] public section
namespace OpenTuring.Calculus.CGB2
open OpenTuring.Encoding.Pairing

/-- Standard numerical interpretation. Other carriers provide their own
operations directly to the shared interpreter. -/
abbrev nativeOperations : Operations Nat where
  decEq := inferInstance
  zero := 0
  one := 1
  two := 2
  add := (· + ·)
  sub := (· - ·)
  succ := (· + 1)
  pair := Cantor.pair
  first := Cantor.unpairLeft
  second := Cantor.unpairRight
  implication := cI
  universal := cQ
  axiom7 := cAxA7
  axiom2 := cAxA2
  axiom5 := cAxA5'
  axiom16 := cAxA16
  axiomG := cAxG

theorem decode_shift {code : Nat} (h : Cantor.unpairLeft code = 0) :
    (decodeStep nativeOperations) code = (.shift, Cantor.unpairRight code) := by
  simp only [decodeStep, h, ↓reduceIte]

theorem decode_mp {code : Nat} (h : Cantor.unpairLeft code = 1) :
    (decodeStep nativeOperations) code = (.mp (Cantor.unpairLeft (Cantor.unpairRight code)),
      Cantor.unpairRight (Cantor.unpairRight code)) := by
  simp only [decodeStep, h, Nat.one_ne_zero, ↓reduceIte]

theorem decode_ax {code a : Nat} (h : Cantor.unpairLeft code = a + 1 + 1) :
    (decodeStep nativeOperations) code = (.ax a (Cantor.unpairLeft (Cantor.unpairRight (Cantor.unpairRight code)))
      (Cantor.unpairLeft (Cantor.unpairRight code)),
      Cantor.unpairRight (Cantor.unpairRight (Cantor.unpairRight code))) := by
  have nonzero : a + 1 + 1 ≠ 0 := by omega
  have notMp : a + 1 + 1 ≠ 1 := by omega
  have index : a + 1 + 1 - 2 = a := by omega
  simp only [decodeStep, h, nonzero, notMp, index, ↓reduceIte]

theorem step_mp_of_match {x : Nat} {m : (Memory Nat)} (matchHyp : m.h = cI m.t (m.d + x)) :
    (stepCommand nativeOperations ⟨[]⟩) (.mp x) m = some ⟨m.d + x, Cantor.pair 0 m.w, m.d + x, 0⟩ :=
  ite_eq_left matchHyp

theorem step_mp_of_mismatch {x : Nat} {m : (Memory Nat)} (mismatch : m.h ≠ cI m.t (m.d + x)) :
    (stepCommand nativeOperations ⟨[]⟩) (.mp x) m = some ⟨0, m.w, m.d + x, 0⟩ := ite_eq_right mismatch

/-- Modus ponens always returns a state, even when its premise does not match. -/
theorem step_mp_eq_some (x : Nat) (m fallback : (Memory Nat)) :
    (stepCommand nativeOperations ⟨[]⟩) (.mp x) m = some (((stepCommand nativeOperations ⟨[]⟩) (.mp x) m).getD fallback) := by
  by_cases matchHyp : m.h = cI m.t (m.d + x) <;> simp [stepCommand, matchHyp]

theorem decode_wrap (cmd : (Command Nat)) (tail : Nat) :
    (decodeStep nativeOperations) ((wrapCommand nativeOperations) cmd tail) = (cmd, tail) := by
  cases cmd with
  | shift => simp [decodeStep, wrapCommand]
  | mp x => simp [decodeStep, wrapCommand]
  | ax a x y =>
    have h1 : a + 2 ≠ 1 := by omega
    have h2 : a + 2 - 2 = a := by omega
    simp [decodeStep, wrapCommand, h1, h2]

end OpenTuring.Calculus.CGB2
