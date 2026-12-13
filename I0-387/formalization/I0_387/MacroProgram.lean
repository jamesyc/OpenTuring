module
public import OpenTuring.RegisterMachine.Observable

/-! Small register programs implementing the stack macros in I0-469's
`NativeResolver`, `NativeReader` and `NativeCons`. Local labels are shared
across all occurrences of an operator. Increment chains encode literal
variables and the four constructor tags. -/
@[expose] public section
namespace I0_387.MacroProgram
open OpenTuring.RegisterMachine.Observable

abbrev Code := Array (Instr Nat Nat)
abbrev Emit := StateM Code Nat
def node (op : Instr Nat Nat) : Emit := do
  let ix := (← get).size
  modify (·.push op)
  return ix
def inc (r k : Nat) : Emit := node (.inc r k)
def dec (r p z : Nat) : Emit := node (.dec r z p)

/-- Reserve a loop header before emitting its back edges. -/
def loop (r k : Nat) (body : Nat → Emit) : Emit := do
  let h ← node .halt
  let p ← body h
  modify (·.set! h (.dec r k p))
  return h

def transfer (a b k : Nat) : Emit := loop a k (inc b)
def duplicate (a b c k : Nat) : Emit := loop a k fun h => do inc b (← inc c h)

def pairing (a b out k : Nat) : Emit := do
  let h ← node .halt
  let debit ← dec a (← transfer a b (← inc out h)) k
  let credit ← inc a (← inc out h)
  modify (·.set! h (.dec b debit credit))
  return h

def push (k : Nat) : Emit := do transfer 2 6 (← pairing 1 6 7 (← transfer 7 2 k))
def split (k : Nat) : Emit :=
  loop 2 k fun h => do inc 7 (← dec 6 h (← transfer 7 6 h))
def increments (r n k : Nat) : Emit :=
  n.foldM (fun _ _ j => inc r j) k
def combine (k : Nat) : Emit := do
  let scaled ← loop 7 k (increments 1 4)
  split (← transfer 7 2 (← pairing 1 6 7 scaled))

/-- Local address 63 denotes the continuation after this operator. -/
def exit : Nat := 63

def emit (c : Char) : Option Emit :=
  match c with
  | 'A' => some (inc 4 exit) | 'B' => some (inc 5 exit) | 'C' => some (inc 3 exit)
  | 'X' => some (loop 4 exit pure) | 'Y' => some (loop 5 exit pure) | 'Z' => some (loop 3 exit pure)
  | 'a' | 'b' | 'c' => some (do
      let r := if c == 'a' then 4 else if c == 'b' then 5 else 3
      push (← duplicate r 6 1 (← transfer 6 r exit)))
  | 'i' | 'm' | 'u' | 'e' => some (do
      let tag := if c == 'i' then 0 else if c == 'm' then 1 else if c == 'u' then 2 else 3
      combine (← increments 1 tag exit))
  | _ => if c.isDigit then some (do push (← increments 1 (c.toNat - '0'.toNat) exit)) else none

def compile (c : Char) : Option (Nat × Code) := do
  let (entry, code) := (← emit c).run #[]
  guard (code.size ≤ exit)
  return (entry, code)

end I0_387.MacroProgram
