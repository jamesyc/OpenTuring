/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Store.Placement

/-! Logical registers used by a CGB2 enumerator. A consumer chooses the physical
register domain and placement; no physical numbering is part of this interface. -/

@[expose] public section
namespace OpenTuring.Calculus.CGB2
universe u v

inductive RegisterRole
  | candidate | top | stack | parameter | depth | hypothesis | scratch₁ | scratch₂ | pending
  deriving DecidableEq, Repr

/-- The logical state required by the enumerator's register realization. -/
structure Registers (Value : Type u) where
  candidate : Value
  top : Value
  stack : Value
  parameter : Value
  depth : Value
  hypothesis : Value
  scratch₁ : Value
  scratch₂ : Value
  pending : Value

namespace Registers
variable {Value : Type u} {Reg : Type v}

/-- Read a named logical register. -/
def get (s : Registers Value) : RegisterRole → Value
  | .candidate => s.candidate
  | .top => s.top
  | .stack => s.stack
  | .parameter => s.parameter
  | .depth => s.depth
  | .hypothesis => s.hypothesis
  | .scratch₁ => s.scratch₁
  | .scratch₂ => s.scratch₂
  | .pending => s.pending

/-- Update a named logical register. -/
@[reducible] def set (s : Registers Value) (role : RegisterRole) (value : Value) : Registers Value :=
  match role with
  | .candidate => { s with candidate := value }
  | .top => { s with top := value }
  | .stack => { s with stack := value }
  | .parameter => { s with parameter := value }
  | .depth => { s with depth := value }
  | .hypothesis => { s with hypothesis := value }
  | .scratch₁ => { s with scratch₁ := value }
  | .scratch₂ => { s with scratch₂ := value }
  | .pending => { s with pending := value }

@[simp] theorem get_set (s : Registers Value) (role : RegisterRole) (value : Value) :
    (s.set role value).get = Store.set s.get role value := by
  funext other
  cases role <;> cases other <;> rfl

/-- Logical updates commute with placement into an arbitrary caller frame. -/
theorem assemble_set [DecidableEq Reg] (placement : Store.Placement RegisterRole Reg)
    (role : RegisterRole) (s : Registers Value) (frame : Store Value Reg) (value : Value) :
    (placement.assemble s.get frame).set (placement.encode role) value =
      placement.assemble (s.set role value).get frame := by
  rw [get_set]
  exact placement.assemble_set s.get frame role value

/-- Complete placements need no default value and have the same update law. -/
theorem assembleTotal_set [DecidableEq Reg] (placement : Store.Placement RegisterRole Reg)
    (covers : placement.Covers) (role : RegisterRole) (s : Registers Value) (value : Value) :
    (placement.assembleTotal covers s.get).set (placement.encode role) value =
      placement.assembleTotal covers (s.set role value).get := by
  rw [get_set]
  exact placement.assembleTotal_set covers s.get role value

end Registers
end OpenTuring.Calculus.CGB2
