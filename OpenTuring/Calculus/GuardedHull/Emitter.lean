module
public import OpenTuring.Calculus.CGB2.Codes

@[expose] public section
namespace OpenTuring.Calculus.GuardedHull.Emitter
structure Registers (V : Type) where
  w : V
  t : V
  p : V
  a : V
  d : V
  h : V

inductive Op where
  | push | addH | addA | addD | imp | inc | readH | readD

def Op.next (i : Nat) : Op → Nat
  | .push => i+8
  | .addH | .addA | .addD => i+5
  | .imp => i+19
  | .inc => i+1
  | .readH | .readD => i+10

/-- Arithmetic used by the postfix evaluator. The stack and cursor are
encoded separately from the list of instructions being checked. -/
structure Operations (V : Type) where
  zero : V
  one : V
  add : V → V → V
  pair : V → V → V
  unpair : V → V × V
  imp : V → V → V

variable {V : Type}

def Op.eval (ops : Operations V) (s : Registers V) : Op → Registers V
  | .push => {s with w := ops.pair s.t s.w, t := ops.zero}
  | .addH => {s with t := ops.add s.t s.h}
  | .addA => {s with t := ops.add s.t s.a}
  | .addD => {s with t := ops.add s.t s.d}
  | .imp => {s with t := ops.imp (ops.unpair s.w).1 s.t, w := (ops.unpair s.w).2}
  | .inc => {s with t := ops.add s.t ops.one}
  | .readH => {s with h := ops.add s.h (ops.unpair s.p).1, p := (ops.unpair s.p).2}
  | .readD => {s with d := ops.add s.d (ops.unpair s.p).1, p := (ops.unpair s.p).2}

def native : Operations Nat :=
  ⟨0, 1, Nat.add, OpenTuring.Encoding.Pairing.Cantor.pair,
    OpenTuring.Encoding.Pairing.Cantor.unpair, OpenTuring.Calculus.CGB2.cI⟩

end OpenTuring.Calculus.GuardedHull.Emitter
