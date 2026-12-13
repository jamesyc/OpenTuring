module
public import OpenTuring.RegisterMachine.Blocks.Semantics
public import Foundation.FirstOrder.Arithmetic.Definability.Absoluteness
public import OpenTuring.RegisterMachine.LoopInvariant

@[expose] public section
namespace OpenTuring.RegisterMachine.Blocks.Eight
open OpenTuring
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace Native
variable {N : Nat} [NeZero N] {program : Program Reg (Fin N)}
def state {N : Nat} [NeZero N] (i : Nat) (s : Bank Nat) : State Reg (Fin N) := ⟨index i, s.get⟩

def Walk (program : Program Reg (Fin N)) (i : Nat) (s : Bank Nat) (j : Nat) (t : Bank Nat) : Prop :=
  ∃ n, PartialRun.advance (step program) (state i s) n = some (state j t)

namespace Walk
variable {i j k l : Nat} {s t u : Bank Nat} {r : Reg}

theorem refl (i : Nat) (s : Bank Nat) : Walk program i s i s := ⟨0, rfl⟩

theorem trans (a : Walk program i s j t) (b : Walk program j t k u) : Walk program i s k u := by
  obtain ⟨n, hn⟩ := a
  obtain ⟨m, hm⟩ := b
  exact ⟨n+m, PartialRun.advance_join hn hm⟩

theorem inc (h : incAt program i r j) (s : Bank Nat) :
    Walk program i s j (s.put r (s.get r + 1)) := by
  have h := h.2.2
  refine ⟨1, ?_⟩
  simp [PartialRun.advance, step, state, h, Bank.put_get]

theorem zero (h : decAt program i r k j)
    (s : Bank Nat) (z : s.get r = 0) : Walk program i s j s := by
  have h := h.2.2.2
  refine ⟨1, ?_⟩
  simp [PartialRun.advance, step, state, h, z]

theorem dec (h : decAt program i r k j)
    (s : Bank Nat) (x : Nat) (z : s.get r = x+1) : Walk program i s k (s.put r x) := by
  have h := h.2.2.2
  refine ⟨1, ?_⟩
  simp [PartialRun.advance, step, state, h, z, Bank.put_get]

theorem jump (h : jumpAt program i j) (s : Bank Nat) : Walk program i s j s := by
  have h := h.2.2
  refine ⟨1, ?_⟩
  simp [PartialRun.advance, step, state, h]

end Walk

/-- Native execution keeps a witness for the number of steps. -/
def execution (program : Program Reg (Fin N)) : Execution program Nat where
  run := Walk program
  refl := Walk.refl
  join := Walk.trans
  inc := Walk.inc
  zero := Walk.zero
  dec := Walk.dec
  jump := Walk.jump
  induct _ z s := Nat.rec z s

end Native

end OpenTuring.RegisterMachine.Blocks.Eight
