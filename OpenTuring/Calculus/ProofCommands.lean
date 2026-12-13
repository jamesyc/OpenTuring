/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import Std

/-! Commands and proof stores for a stack-based proof search. -/
@[expose] public section
namespace OpenTuring.Calculus.ProofCommands

inductive Command (α : Type := Nat) where
  | mp (operand : α)
  | drop (operand : α)
  | nip (operand : α)
  | extra (operand : α)
  | ax (mode operand parameter formula : α)
  deriving DecidableEq, Repr

structure ProofStore (α : Type := Nat) where
  top : α
  stack : α
  operand : α
  cache : α
  deriving DecidableEq, Repr

/-- The effect of a sequence of commands on an arbitrary proof store. -/
def executeCommands {α Store : Type} (exec : Command α → Store → Option Store) :
    List (Command α) → Store → Option Store
  | [], s => some s
  | c :: cs, s => (exec c s).bind (executeCommands exec cs)

theorem executeCommands_append {α Store : Type} (exec : Command α → Store → Option Store)
    (first rest : List (Command α)) (start : Store) :
    executeCommands exec (first ++ rest) start =
      (executeCommands exec first start).bind (executeCommands exec rest) := by
  induction first generalizing start with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, executeCommands]
    cases exec c start
    · rfl
    · next mid => exact ih mid

end OpenTuring.Calculus.ProofCommands
