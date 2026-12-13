/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OpenTuring.Calculus.CGB2.Registers

/-! An optional nine-register placement for the enumerator. -/
@[expose] public section
namespace OpenTuring.Calculus.CGB2.Registers.Nine
open OpenTuring.Calculus.CGB2

/-- Physical register allocation, in the order of the logical roles. -/
@[reducible] def registerPlacement : OpenTuring.Store.Placement RegisterRole (Fin 9) where
  encode
    | .candidate => 0
    | .top => 1
    | .stack => 2
    | .parameter => 3
    | .depth => 4
    | .hypothesis => 5
    | .scratch₁ => 6
    | .scratch₂ => 7
    | .pending => 8
  decode
    | ⟨0, _⟩ => some .candidate
    | ⟨1, _⟩ => some .top
    | ⟨2, _⟩ => some .stack
    | ⟨3, _⟩ => some .parameter
    | ⟨4, _⟩ => some .depth
    | ⟨5, _⟩ => some .hypothesis
    | ⟨6, _⟩ => some .scratch₁
    | ⟨7, _⟩ => some .scratch₂
    | ⟨8, _⟩ => some .pending
  decode_encode role := by cases role <;> rfl
  encode_decode {reg} {role} decoded := by
    match reg with
    | ⟨0, _⟩ => cases role <;> cases decoded <;> rfl
    | ⟨1, _⟩ => cases role <;> cases decoded <;> rfl
    | ⟨2, _⟩ => cases role <;> cases decoded <;> rfl
    | ⟨3, _⟩ => cases role <;> cases decoded <;> rfl
    | ⟨4, _⟩ => cases role <;> cases decoded <;> rfl
    | ⟨5, _⟩ => cases role <;> cases decoded <;> rfl
    | ⟨6, _⟩ => cases role <;> cases decoded <;> rfl
    | ⟨7, _⟩ => cases role <;> cases decoded <;> rfl
    | ⟨8, _⟩ => cases role <;> cases decoded <;> rfl

theorem registerPlacement_covers : registerPlacement.Covers := by
  intro reg
  match reg with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl

/-- Assemble a physical frame from the nine logical values. -/
@[reducible] def registers {Value : Type u} (np t w a d h s1 s2 pl : Value) : Fin 9 → Value :=
  registerPlacement.assembleTotal registerPlacement_covers
    (Registers.get ⟨np, t, w, a, d, h, s1, s2, pl⟩)

end OpenTuring.Calculus.CGB2.Registers.Nine
