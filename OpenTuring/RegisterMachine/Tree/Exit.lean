/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-! Structured control outcomes, independent of tree navigation and execution. -/
@[expose] public section
namespace OpenTuring.RegisterMachine.ProgramTree

/-- Control leaving a structured subtree. Depths count matching enclosing branches. -/
inductive Exit : Type where
  | norm
  | brk (depth : Nat)
  | cont (depth : Nat)
  | contBrk (depth : Nat)
  | halt
  deriving DecidableEq, Repr

end OpenTuring.RegisterMachine.ProgramTree
