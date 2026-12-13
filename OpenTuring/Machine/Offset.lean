/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import OpenTuring.Machine.PartialRun
public import OpenTuring.Machine.Packed.Format

/-! A binary, two-way-infinite tape. Each side of the head is a stack of
bits encoded little-endian. The omitted high bits of either stack are all
zero. The left stack starts immediately to the left of the head, and the
right stack starts at the head. -/

@[expose] public section
namespace OpenTuring.Machine.Offset

/-- Rows are digits of the supplied binary format, ordered by state and read bit starting
with the least significant digit. Zero means no row. A move is a digit
`1 + 4*q + 2*d + b`, writing bit `b` and entering state `q`.
Direction `d = 1` moves right. -/
structure Table (format : Packed.RowFormat) where
  bits : Nat
  deriving DecidableEq, Repr

/-- A bounded offset digit. Its type excludes carry into the next row. -/
abbrev Row (format : Packed.RowFormat) := Fin format.radix

variable {format : Packed.RowFormat}

/-- Tag a literal with its explicitly chosen row format. -/
def Table.ofBits (bits : Nat) : Table format := ⟨bits⟩

/-- Pack bounded rows, with row zero in the least significant position. -/
def Table.ofRows (rows : List (Row format)) : Table format :=
  ⟨rows.foldr (fun row rest => row.val + format.radix * rest) 0⟩

structure Config where
  state : Nat
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

def bit (n : Nat) : Bool := n % 2 == 1

def push (b : Bool) (tail : Nat) : Nat := b.toNat + 2 * tail

def digit (table : Table format) (index : Nat) : Nat :=
  table.bits / format.radix ^ index % format.radix

def row (table : Table format) (q : Nat) (read : Bool) : Nat :=
  digit table (2 * q + read.toNat)

/-- Shift-based lookup for finite verifiers that repeatedly read the same literal. -/
def rowFast (table : Table format) (q : Nat) (read : Bool) : Nat :=
  (table.bits >>> (format.width * (2 * q + read.toNat))) % format.radix

theorem rowFast_eq (table : Table format) (q : Nat) (read : Bool) :
    rowFast table q read = row table q read := by
  rw [rowFast, row, digit, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- Apply a known transition code to the current tape. -/
def move (code : Nat) (left right : Nat) : Config :=
  if bit (code / 2) then
    ⟨code / 4, push (bit code) left, right / 2⟩
  else
    ⟨code / 4, left / 2, push (bit left) (push (bit code) (right / 2))⟩

def step (table : Table format) (c : Config) : Option Config :=
  match row table c.state (bit c.right) with
  | 0 => none
  | code + 1 => some (move code c.left c.right)

def blank (state : Nat) : Config := ⟨state, 0, 0⟩

@[simp] theorem bit_push (b : Bool) (tail : Nat) : bit (push b tail) = b := by
  cases b <;> unfold bit push <;> simp <;> omega

@[simp] theorem pop_push (b : Bool) (tail : Nat) : push b tail / 2 = tail := by
  cases b <;> unfold push <;> simp <;> omega

/-- Encoding of a nonterminal row in the literal table. -/
def transitionCode (write right : Bool) (next : Nat) : Nat :=
  4 * next + 2 * right.toNat + write.toNat + 1

/-- Construct a nonterminal digit only when all fields fit, including the one-unit
offset reserved for the absent transition. -/
def transition (write right : Bool) (next : Nat) : Option (Row format) :=
  if bound : transitionCode write right next < format.radix then
    some ⟨transitionCode write right next, bound⟩
  else none

theorem transition_some_iff {write right : Bool} {next : Nat} {row : Row format} :
    transition write right next = some row ↔ row.val = transitionCode write right next := by
  unfold transition
  split
  · simp only [Option.some.injEq]
    constructor
    · intro h; exact congrArg Fin.val h.symm
    · intro h; exact Fin.ext h.symm
  · rename_i tooLarge
    constructor
    · intro impossible; cases impossible
    · intro same; exact (tooLarge (same ▸ row.isLt)).elim

theorem transition_fits {write right : Bool} {next : Nat} {row : Row format}
    (encoded : transition write right next = some row) : transitionCode write right next < format.radix := by
  rw [← transition_some_iff.mp encoded]
  exact row.isLt

@[simp] theorem digit_ofRows_zero (first : Row format) (rest : List (Row format)) :
    digit (Table.ofRows (first :: rest)) 0 = first.val := by
  simp [digit, Table.ofRows, Nat.add_mod, Nat.mod_eq_of_lt first.isLt]

theorem step_right {table : Table format} {q t : Nat} {read write : Bool}
    (edge : row table q read = transitionCode write true t) (l r : Nat) :
    step table ⟨q, l, push read r⟩ = some ⟨t, push write l, r⟩ := by
  simp only [step, bit_push, edge, transitionCode]
  have state : (4 * t + 2 * true.toNat + write.toNat) / 4 = t := by
    cases write <;> simp <;> omega
  have direction : bit ((4 * t + 2 * true.toNat + write.toNat) / 2) = true := by
    cases write <;> simp [bit] <;> omega
  have cell : bit (4 * t + 2 * true.toNat + write.toNat) = write := by
    cases write <;> simp [bit] <;> omega
  simp only [move, direction, ite_true, cell, state, pop_push]

theorem step_left {table : Table format} {q t : Nat} {read write : Bool}
    (edge : row table q read = transitionCode write false t) (a : Bool) (l r : Nat) :
    step table ⟨q, push a l, push read r⟩ = some ⟨t, l, push a (push write r)⟩ := by
  simp only [step, bit_push, edge, transitionCode]
  have state : (4 * t + 2 * false.toNat + write.toNat) / 4 = t := by
    cases write <;> simp <;> omega
  have direction : bit ((4 * t + 2 * false.toNat + write.toNat) / 2) = false := by
    cases write <;> simp [bit] <;> omega
  have cell : bit (4 * t + 2 * false.toNat + write.toNat) = write := by
    cases write <;> simp [bit] <;> omega
  simp only [move, direction, Bool.false_eq_true, ite_false, cell, state, bit_push, pop_push]

end OpenTuring.Machine.Offset
