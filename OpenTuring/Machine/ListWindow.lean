/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT
-/
module

public import Init.Data.List.Basic

/-! The two lists describe a finite tape window with the scanned symbol first
on the right. A missing next state is a terminal transition. Reaching an edge
without the required cell gives no step. -/

@[expose] public section

namespace OpenTuring.Machine.ListWindow

variable {Q : Type u} (transition : Q → Bool → Bool × Bool × Option Q)

/-- The transition supplies the written bit, whether to move right, and the next state. -/
def step (q : Q) (left right : List Bool) : Option (Option Q × List Bool × List Bool) :=
  match right with
  | [] => none
  | read :: rest =>
    let (write, moveRight, next) := transition q read
    if moveRight then some (next, write :: left, rest)
    else match left with
      | [] => none
      | bit :: tail => some (next, tail, bit :: write :: rest)

/-- Use one unit of fuel for each stop test, starting with the initial window. -/
def run (stop : Q → List Bool → Bool) :
    Nat → Q → List Bool → List Bool → Option (Q × List Bool × List Bool)
  | 0, _, _, _ => none
  | fuel + 1, q, left, right =>
    if stop q left then some (q, left, right)
    else match step transition q left right with
      | some (some next, left', right') => run stop fuel next left' right'
      | _ => none

/-- Execute one step before beginning the stop tests. -/
def run1 (stop : Q → List Bool → Bool) (fuel : Nat) (q : Q)
    (left right : List Bool) : Option (Q × List Bool × List Bool) :=
  match step transition q left right with
  | some (some next, left', right') => run transition stop fuel next left' right'
  | _ => none

/-- Recognize a terminal transition within the given fuel. -/
def runHalt : Nat → Q → List Bool → List Bool → Bool
  | 0, _, _, _ => false
  | fuel + 1, q, left, right =>
    match step transition q left right with
    | some (none, _, _) => true
    | some (some next, left', right') => runHalt fuel next left' right'
    | none => false

theorem run_empty_ne_cons (stop : Q → List Bool → Bool) (fuel : Nat) (q : Q) (left : List Bool)
    {q' : Q} {left' : List Bool} {bit : Bool} {rest : List Bool} :
    run transition stop fuel q left [] ≠ some (q', left', bit :: rest) := by
  cases fuel with
  | zero => simp [run]
  | succ fuel => by_cases hit : stop q left <;> simp [run, hit, step]

theorem runHalt_empty (fuel : Nat) (q : Q) (left : List Bool) :
    runHalt transition fuel q left [] = false := by
  cases fuel <;> rfl

end OpenTuring.Machine.ListWindow
