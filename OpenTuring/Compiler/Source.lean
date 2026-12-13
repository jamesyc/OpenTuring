module
public import OpenTuring.Compiler.Program
@[expose] public section

open OpenTuring

namespace OpenTuring.Compiler.Source

variable {Reg : Type u} [DecidableEq Reg]

def inc (r : Reg) : (Program Reg) := .op (.inc r)
def dec (r : Reg) : (Program Reg) := .op (.decNZ r)
def break_ (n : Nat) : (Program Reg) := .op (.break_ n)
def continue_ (extra : Nat) : (Program Reg) := .op (.continue_ extra)
def halt : (Program Reg) := .op .halt

/-- Sequences in the source builder associate to the right, with an empty
list used as an identity. -/
def block : List (Program Reg) → (Program Reg)
  | [] => break_ 0
  | [p] => p
  | p :: q :: ps => .seq p (block (q :: ps))

/-- Test before every iteration. A positive value is decremented before the body;
zero terminates the loop without running the body. -/
def whileDecrementing (r : Reg) (body : (Program Reg)) : (Program Reg) :=
  .seq (dec r) (.seq body (continue_ 1))

def clear (r : Reg) : (Program Reg) := .seq (dec r) (continue_ 0)

/-- Zero skips the body. A positive value is decremented before running it. -/
def decrementIfPositive (r : Reg) (body : (Program Reg)) : (Program Reg) := .seq (dec r) body

/-- Test the original value. Zero runs the body with the store intact. A positive value
skips the body and consumes one unit of the tested register. -/
def ifZeroElseDecrement (r : Reg) (body : (Program Reg)) : (Program Reg) :=
  .seq (.seq (dec r) (break_ 1)) body

def move (src dst : Reg) : (Program Reg) := whileDecrementing src (inc dst)

def unpair (first second src : Reg) : (Program Reg) :=
  whileDecrementing src (.seq (inc second) (ifZeroElseDecrement first (move second first)))

end OpenTuring.Compiler.Source
