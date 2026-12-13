/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import OpenTuring.Machine.Offset

@[expose] public section
namespace OpenTuring.Machine.Offset

variable {format : OpenTuring.Machine.Packed.RowFormat}

theorem push_bit_pop (n : Nat) : push (bit n) (n / 2) = n := by
  have parity : (bit n).toNat = n % 2 := by
    cases h : bit n
    · have even : n % 2 ≠ 1 := fun odd => by simp [bit, odd] at h
      simp only [Bool.toNat_false]
      omega
    · have odd : n % 2 = 1 := by simpa only [bit, beq_iff_eq] using h
      simp only [Bool.toNat_true, odd]
  unfold push
  omega

/-- Known tape cells around the head; all cells outside the window are arbitrary. -/
structure Window where
  state : Nat
  left : List Bool
  right : List Bool
  deriving DecidableEq, Repr

def Window.extend (window : Window) (left right : Nat) : Config :=
  ⟨window.state, window.left.foldr push left, window.right.foldr push right⟩

def Window.stepBy (lookup : Nat → Bool → Nat) (window : Window) : Option Window := do
  let (read :: right) := window.right | none
  let (code + 1) := lookup window.state read | none
  if bit (code / 2) then
    return ⟨code / 4, bit code :: window.left, right⟩
  else
    let (cell :: left) := window.left | none
    return ⟨code / 4, left, cell :: bit code :: right⟩

def Window.step (table : Table format) (window : Window) : Option Window :=
  window.stepBy (row table)

def Window.stepFast (table : Table format) (window : Window) : Option Window :=
  window.stepBy (rowFast table)

@[simp] theorem Window.stepFast_eq (table : Table format) (w : Window) :
    w.stepFast table = w.step table := by
  simp only [Window.stepFast, Window.step, funext (fun q => funext (rowFast_eq table q))]

theorem Window.step_extend {table : Table format} {a b : Window}
    (result : a.step table = some b) (left right : Nat) :
    OpenTuring.Machine.Offset.step table (a.extend left right) = some (b.extend left right) := by
  obtain ⟨q, l, r⟩ := a
  cases r with
  | nil => simp [Window.step, Window.stepBy] at result
  | cons read r =>
    cases h : row table q read with
    | zero => simp [Window.step, Window.stepBy, h] at result
    | succ code =>
      cases direction : bit (code / 2)
      · cases l with
        | nil => simp [Window.step, Window.stepBy, h, direction] at result
        | cons cell l =>
          simp [Window.step, Window.stepBy, h, direction] at result
          subst b
          simp [Window.extend, OpenTuring.Machine.Offset.step, h, move, direction]
      · simp [Window.step, Window.stepBy, h, direction] at result
        subst b
        simp [Window.extend, OpenTuring.Machine.Offset.step, h, move, direction]

theorem Window.run_extend {table : Table format} {a b : Window} {n : Nat}
    (result : OpenTuring.PartialRun.advance (Window.step table) a n = some b) (left right : Nat) :
    OpenTuring.PartialRun.advance (OpenTuring.Machine.Offset.step table) (a.extend left right) n = some (b.extend left right) := by
  exact OpenTuring.PartialRun.advance_preserves (fun window => window.extend left right)
    (fun moved => Window.step_extend moved left right) result

end OpenTuring.Machine.Offset
