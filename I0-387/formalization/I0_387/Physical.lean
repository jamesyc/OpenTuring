module
public import OpenTuring.RegisterMachine.Observable
public import I0_387.Machine
public import OpenTuring.Machine.Offset.WindowWalk

/-! Execute literal transitions on the 75 known cells [−14,60].
Every successful walk has a uniform proof for arbitrary exterior tape.
Cross the whole known prefix before dispatch: at its right edge the selector
has already processed every embedded address zero. -/

@[expose] public section
namespace I0_387
open OpenTuring.Machine.Offset OpenTuring.RegisterMachine.Observable

namespace Physical

/-- Negative cells, nearest first, then the logical address complemented and
zero-extended to the 61-bit physical prefix. -/
def guardBits : List Bool := false :: true :: List.replicate 12 false

/-- The physical address field holds the complemented bits, least significant first. -/
def addressBits : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, a => (!(bit a)) :: addressBits n (a / 2)

def readBits (bits : List Bool) : Nat := bits.foldr (fun b => push (!b)) 0

private theorem addressBits_readBits (bits : List Bool) :
    addressBits bits.length (readBits bits) = bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simpa [addressBits, readBits, bit_push, pop_push] using congrArg (List.cons b) ih

def boundary (a : Nat) : Window := ⟨202, guardBits, addressBits 61 a⟩

def address (w : Window) : Option Nat :=
  if w.state == 202 && w.left == guardBits && w.right.length == 61 then
    some (readBits w.right)
  else none

theorem address_exact {w : Window} {a : Nat} (h : address w = some a) : w = boundary a := by
  rcases w with ⟨q,l,r⟩
  unfold address at h
  split at h
  · rename_i valid
    simp only [Bool.and_eq_true, beq_iff_eq] at valid
    obtain ⟨⟨rfl, rfl⟩, len⟩ := valid
    obtain rfl := Option.some.inj h
    simp [boundary, ← len, addressBits_readBits]
  · contradiction

def walk (fuel : Nat) (w : Window) : Option Window :=
  (Window.runUntil offsetMachine (fun q => q == 202 || q == 387) fuel w).forget

def depart (w : Window) : Option Window := (w.stepFast offsetMachine).bind (walk 200)

/-- Re-enter the known window at offset 60, scanning toward the address. -/
def returnWindow (reader : Nat) (w : Window) : Option Window := do
  let cell :: rest := w.left | none
  return ⟨reader, rest, [cell]⟩

def returnAddress (reader : Nat) (w : Window) : Option Nat := do
  address (← walk 200 (← returnWindow reader w))

/-- At the gate, level 2 is physical register zero. These states have already
crossed any embedded prefix zeros. The lists are ordered by physical slot. -/
def incAtGate : List Nat := [48,67,78,73,99,84,63,39,51]
def decAtGate : List Nat := [56,40,29,16,62,52,72,49,54]
def logicalSlot : List Nat := [4,1,2,3,5,7,0,6,8]

inductive Dispatch where
  | pure (address : Nat)
  | observe (instr : Instr Nat Nat)
  deriving Repr, DecidableEq

def dispatch (a : Nat) : Option Dispatch := do
  guard (a < 2^61)
  let w ← depart (boundary a)
  if w.state == 387 then return .observe .halt
  if w.state == 202 then return .pure (← address w)
  guard (w.right.isEmpty && w.left.length == 75 && w.left.head? == some true)
  let pos ← returnAddress 147 w
  if let some i := incAtGate.idxOf? w.state then return .observe (.inc (← logicalSlot[i]?) pos)
  let i ← decAtGate.idxOf? w.state
  return .observe (.dec (← logicalSlot[i]?) (← returnAddress 109 w) pos)

def observe : Nat → Nat → Option (Instr Nat Nat)
  | 0, _ => none
  | fuel+1, a => do
    match ← dispatch a with
    | .observe i => return i
    | .pure next => observe fuel next

end Physical

/-- The compact register control obtained from the literal machine.
Unresolved paths and out-of-frame queries return `none`. -/
def physicalStep : OpenTuring.RegisterMachine.Observable.Program Nat Nat := Physical.observe 7

end I0_387
