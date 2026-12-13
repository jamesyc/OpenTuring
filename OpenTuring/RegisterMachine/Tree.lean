/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT

Adapted from the upstream Cryptids parametric binary-tree program resolver.
See OpenTuring/NOTICE.md for attribution and the repository LICENSE for the MIT terms.
-/
module

public import OpenTuring.RegisterMachine.Basic
public import OpenTuring.RegisterMachine.Bypass

/-! Resolve a finite binary tree with structured jumps to a native register program. -/

@[expose] public section

namespace OpenTuring.RegisterMachine

/-- Primitive leaf instruction in a structured binary-tree program
with fused increment and clear forms. -/
inductive DAGPrim (R : Nat) : Type where
  | inc (reg : Fin R)
  | dec (reg : Fin R)
  | clrDec (reg : Fin R)
  | breakTo (depth : Nat)
  | continueTo (depth : Nat)
  | incContinue (reg : Fin R) (depth : Nat)
  | incBreak (reg : Fin R) (depth : Nat)
  | decCont1 (reg : Fin R)
  | jmpSib
  | jmpLR
  | jmpRZ
  | halt
  deriving DecidableEq, Repr

/-- A logical binary program tree with cached leaf counts. -/
inductive ProgramTree (R : Nat) : Type where
  | leaf (op : DAGPrim R)
  | node (leafCount : Nat) (left right : ProgramTree R)
  deriving DecidableEq, Repr

namespace ProgramTree

variable {Reg : Type u}

def size {R : Nat} : ProgramTree R → Nat
  | .leaf _ => 1
  | .node n _ _ => n

/-- Structural validity checks cached counts. Jump validity is determined by
resolution: depth zero is meaningful (continue at this site, or advance to its
successor), and a jump beyond the available context is rejected by the resolver. -/
def wellFormed {R : Nat} : ProgramTree R → Bool
  | .leaf _ => true
  | .node n l r => (n == size l + size r) && wellFormed l && wellFormed r

def nthSiteAux {R : Nat} (t : ProgramTree R) (i : Nat) (revPre : List Bool) :
    Option (List Bool × DAGPrim R) :=
  match t with
  | .leaf op => if i = 0 then some (revPre.reverse, op) else none
  | .node _ l r =>
    if i < size l then nthSiteAux l i (false :: revPre)
    else nthSiteAux r (i - size l) (true :: revPre)

def nthSite {R : Nat} (t : ProgramTree R) (i : Nat) : Option (List Bool × DAGPrim R) :=
  t.nthSiteAux i []

def locate {R : Nat} (t : ProgramTree R) (path : List Bool) (base : Nat := 0) : Option Nat :=
  match path, t with
  | [], _ => some base
  | _, .leaf _ => if path.all (!·) then some base else none
  | false :: p, .node _ l _ => locate l p base
  | true :: p, .node _ l r => locate r p (base + size l)

def succPathRev : List Bool → Option (List Bool)
  | [] => none
  | false :: p => some (true :: p)
  | true :: p => (succPathRev p).map (false :: ·)

def succPath (path : List Bool) : Option (List Bool) :=
  (succPathRev path.reverse).map List.reverse

def cutPathRev (edge : Bool) : Nat → List Bool → Option (List Bool)
  | 0, p => some p
  | _ + 1, [] => none
  | d + 1, b :: p => if b = edge then cutPathRev edge d p else cutPathRev edge (d + 1) p

def cutPath (path : List Bool) (edge : Bool) (depth : Nat) : Option (List Bool) :=
  (cutPathRev edge depth path.reverse).map List.reverse

def afterPath {R : Nat} (t : ProgramTree R) (path : List Bool) : Option Nat :=
  (succPath path).bind (t.locate ·)

theorem afterPath_eq {R : Nat} (t : ProgramTree R) (path : List Bool) :
    t.afterPath path = (succPath path).bind (fun p => t.locate p) := rfl

/-- Resolve an instruction using a supplied path index. Tree and DAG representations share this resolver. -/
def resolveWith {R : Nat} (size : Nat) (locate : List Bool → Option Nat) (physReg : Fin R → Reg)
    (site : List Bool × DAGPrim R) : Option (Instruction Reg (Fin size)) :=
  let (path, op) := site
  let after := fun path => (succPath path).bind locate
  let mkFin (k : Nat) : Option (Fin size) := if h : k < size then some ⟨k, h⟩ else none
  match op with
  | .inc r => (after path).bind fun k => (mkFin k).map (.inc (physReg r))
  | .dec r =>
    (cutPath path false 1).bind fun scope =>
    (after scope).bind fun z =>
    (after path).bind fun nz =>
    (mkFin z).bind fun zF =>
    (mkFin nz).map fun nzF => .decNZ (physReg r) zF nzF
  | .clrDec r =>
    (after path).bind fun z =>
    (locate path).bind fun nz =>
    (mkFin z).bind fun zF =>
    (mkFin nz).map fun nzF => .decNZ (physReg r) zF nzF
  | .breakTo d =>
    (cutPath path false d).bind fun scope =>
    (after scope).bind fun k => (mkFin k).map .jmp
  | .continueTo d =>
    (cutPath path true d).bind fun scope =>
    (locate scope).bind fun k => (mkFin k).map .jmp
  | .incContinue r d =>
    (cutPath path true d).bind fun scope =>
    (locate scope).bind fun k => (mkFin k).map (.inc (physReg r))
  | .incBreak r d =>
    (cutPath path false d).bind fun scope =>
    (after scope).bind fun k => (mkFin k).map (.inc (physReg r))
  | .decCont1 r =>
    (cutPath path true 2).bind fun zScope =>
    (after zScope).bind fun z =>
    (cutPath path true 1).bind fun nzScope =>
    (locate nzScope).bind fun nz =>
    (mkFin z).bind fun zF =>
    (mkFin nz).map fun nzF => .decNZ (physReg r) zF nzF
  | .jmpSib =>
    if path.getLast? == some false then
      (locate (path.dropLast ++ [true])).bind fun k => (mkFin k).map .jmp
    else none
  | .jmpLR =>
    if !path.isEmpty then
      (locate (path.dropLast ++ [false, true])).bind fun k => (mkFin k).map .jmp
    else none
  | .jmpRZ =>
    if path.getLast? == some true then
      (cutPath path.dropLast true 1).bind fun scope =>
      (after scope).bind fun k => (mkFin k).map .jmp
    else none
  | .halt => some .halt

/-- Resolve one site in the concrete tree representation. -/
def resolveSite {R : Nat} (t : ProgramTree R) (physReg : Fin R → Reg)
    (site : List Bool × DAGPrim R) : Option (Instruction Reg (Fin t.size)) :=
  resolveWith t.size (fun path => t.locate path) physReg site

/-- Look up a path without conflating a missing leaf with the root path. -/
def sitePath? {R : Nat} (t : ProgramTree R) (pc : Nat) : Option (List Bool) :=
  (t.nthSite pc).map Prod.fst

/-- Read and resolve a leaf. An explicit halt returns `some .halt`. -/
def instruction? {R : Nat} (t : ProgramTree R) (physReg : Fin R → Reg) (pc : Nat) :
    Option (Instruction Reg (Fin t.size)) :=
  (t.nthSite pc).bind (t.resolveSite physReg)

/-- Totalize a partial resolver with an explicit caller-selected failure policy.
Use `Checked.program` when all instructions must resolve successfully. -/
def programWithFallback {R : Nat} (t : ProgramTree R) (physReg : Fin R → Reg)
    (fallback : Program Reg (Fin t.size)) : Program Reg (Fin t.size) :=
  fun pc => (t.instruction? physReg pc.val).getD (fallback pc)

/-- First error encountered while checking a structured register program. -/
inductive ResolutionError where
  | malformedTree
  | missingSite (pc : Nat)
  | unresolved (pc : Nat) (path : List Bool)
  deriving DecidableEq, Repr

/-- Check cached counts, then resolve the selected sites in PC order.
The default checks the whole program. Reachability of a selected set is a separate obligation. -/
def resolutionError? {R : Nat} (t : ProgramTree R) (selected : Fin t.size → Bool := fun _ => true) :
    Option ResolutionError :=
  if t.wellFormed then
    (List.finRange t.size).findSome? fun pc =>
      if selected pc && (t.instruction? id pc.val).isNone then
        some (match t.sitePath? pc.val with
          | none => .missingSite pc.val
          | some path => .unresolved pc.val path)
      else none
  else some .malformedTree

/-- Inline `CLR` variant of `program`: when `.continueTo 1` is the right sibling of `.dec r`,
shortcut the jump to `.dec r`'s body. -/
def inlineWithFallback {R : Nat} (t : ProgramTree R) (physReg : Fin R → Reg)
    (fallback : Program Reg (Fin t.size)) : Program Reg (Fin t.size) :=
  fun pc =>
    let ins := t.programWithFallback physReg fallback pc
    match ins with
    | .jmp i =>
      if _h : i.val + 1 = pc.val then
        match t.nthSite i.val, t.nthSite pc.val with
        | some (p0, .dec _), some (p1, .continueTo 1) =>
          if p0.length == p1.length && p0.dropLast == p1.dropLast &&
              p0.getLast? == some false && p1.getLast? == some true then
            t.programWithFallback physReg fallback i
          else ins
        | _, _ => ins
      else ins
    | _ => ins

/-- Register mapping commutes with resolving a site. -/
theorem resolveSite_map {R : Nat} (t : ProgramTree R) (p : Fin R → Reg)
    (site : List Bool × DAGPrim R) :
    t.resolveSite p site = (t.resolveSite id site).map (Instruction.map p id) := by
  rcases site with ⟨path, op⟩
  cases op <;> simp [resolveSite, resolveWith, Option.map_bind, Function.comp_def, Instruction.map,
    apply_ite] <;> split <;> simp_all

/-- The diagnostic passes exactly when the tree is well formed and each selected leaf resolves.
This form also accepts certificates proved in smaller ranges. -/
theorem resolutionError?_eq_none_iff {R : Nat} (t : ProgramTree R) (selected : Fin t.size → Bool) :
    t.resolutionError? selected = none ↔ t.wellFormed = true ∧
      ∀ pc : Fin t.size, selected pc = true → (t.instruction? id pc.val).isSome = true := by
  unfold resolutionError?
  cases hw : t.wellFormed with
  | false => simp
  | true =>
    simp only [ite_true, true_and, List.findSome?_eq_none_iff, List.mem_finRange, true_implies]
    constructor
    · intro checked pc active
      have valid := checked pc
      cases h : t.instruction? id pc.val <;> simp_all
    · intro resolved pc
      cases active : selected pc with
      | false => simp
      | true =>
        obtain ⟨instruction, h⟩ := Option.isSome_iff_exists.mp (resolved pc active)
        simp [h]

/-- Every selected site resolves to its compiled instruction under any register map. -/
theorem instruction?_of_checked {R : Nat} {t : ProgramTree R} {selected : Fin t.size → Bool}
    (checked : t.resolutionError? selected = none) (p : Fin R → Reg)
    (pc : Fin t.size) (hpc : selected pc = true)
    (fallback : Program Reg (Fin t.size)) :
    t.instruction? p pc.val = some (t.programWithFallback p fallback pc) := by
  have resolved := ((t.resolutionError?_eq_none_iff selected).mp checked).2 pc hpc
  cases hs : t.nthSite pc.val with
  | none => simp [instruction?, hs] at resolved
  | some site =>
    cases hr : t.resolveSite id site with
    | none => simp [instruction?, hs, hr] at resolved
    | some ins => simp [programWithFallback, instruction?, hs, resolveSite_map t p, hr]

/-- Resolve before or after applying the register map, mapping the failure policy too. -/
theorem program_map {R : Nat} (t : ProgramTree R) (p : Fin R → Reg)
    (fallback : Program (Fin R) (Fin t.size)) (pc : Fin t.size) :
    t.programWithFallback p (fun pc => (fallback pc).map p id) pc =
      (t.programWithFallback id fallback pc).map p id := by
  unfold programWithFallback instruction?
  cases t.nthSite pc.val with
  | none => rfl
  | some site =>
    simp only [Option.bind_some, resolveSite_map t p]
    cases t.resolveSite id site <;> rfl

private theorem decrement_ne_jump {R : Nat} (t : ProgramTree R) (p : Fin R → Reg)
    (fallback : Program Reg (Fin t.size))
    (noJump : ∀ pc target, fallback pc ≠ .jmp target)
    (pc : Fin t.size) {path : List Bool} {r : Fin R}
    (h : t.nthSite pc.val = some (path, .dec r)) (j : Fin t.size) :
    t.programWithFallback p fallback pc ≠ .jmp j := by
  simp only [programWithFallback, instruction?, h, Option.bind_some, resolveSite, resolveWith]
  intro hx
  rcases Option.getD_eq_iff.mp hx with h | ⟨_, e⟩
  · simp [Option.bind_eq_some_iff] at h
  · exact noJump pc j e

/-- Each inlined jump enters a decrement leaf, so the existing native bypass
theorem applies to the resolved program. -/
theorem inline_bypasses {R : Nat} (t : ProgramTree R) (p : Fin R → Reg)
    (fallback : Program Reg (Fin t.size)) (noJump : ∀ pc target, fallback pc ≠ .jmp target) :
    Bypasses (t.programWithFallback p fallback) (t.inlineWithFallback p fallback) := by
  intro pc
  unfold inlineWithFallback
  dsimp only
  split
  next dst jump =>
    split
    next adjacent =>
      split
      next _ _ _ dec _ =>
        split
        · exact Or.inr ⟨dst, jump, rfl, decrement_ne_jump t p fallback noJump dst dec⟩
        · exact Or.inl rfl
      next => exact Or.inl rfl
    next => exact Or.inl rfl
  next => exact Or.inl rfl

end ProgramTree

namespace ProgramTree

/-- Construct an internal node with the correct cached leaf count. -/
def branch {R : Nat} (left right : ProgramTree R) : ProgramTree R :=
  .node (left.size + right.size) left right

@[simp] theorem branch_size {R : Nat} (left right : ProgramTree R) :
    (branch left right).size = left.size + right.size := rfl

@[simp] theorem branch_wellFormed {R : Nat} (left right : ProgramTree R) :
    (branch left right).wellFormed = (left.wellFormed && right.wellFormed) := by
  simp [branch, ProgramTree.wellFormed]

end ProgramTree
end OpenTuring.RegisterMachine
