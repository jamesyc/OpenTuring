module
import OpenTuring.RegisterMachine.Macros
import OpenTuring.RegisterMachine.RegisterGuard

set_option warningAsError true
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Theory.NF.Axioms
  OpenTuring.Theory.ZF.Axioms

open OpenTuring OpenTuring.RegisterMachine OpenTuring.RegisterMachine.Macros
open OpenTuring.Encoding.Pairing

private inductive Register where
  | output | top | work
  deriving DecidableEq

private def registers (output top work : Nat) : Register → Nat
  | .output => output
  | .top => top
  | .work => work

private def program : Program Register Nat
  | 0 => .inc .top 1
  | 1 => .decNZ .work 3 2
  | 2 => .inc .output 0
  | 3 => .decNZ .top 5 4
  | 4 => .inc .work 3
  | 5 => .decNZ .work 6 1
  | _ => .halt

private theorem view : ThreeView registers .output .top .work := by
  constructor
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intros; funext r; cases r <;> rfl
  · intros; funext r; cases r <;> rfl
  · intros; funext r; cases r <;> rfl

private theorem code : PairCode program .output .top .work Fin.val 6 := by decide

-- Independent labels and an inductive register domain; neither a machine's
-- physical register order nor a library-specific eight-register bank is used.
example (left right : Nat) :
    ∃ n, PartialRun.advance (step program) ⟨0, registers 0 left right⟩ n =
      some ⟨6, registers (Cantor.pair left right) 0 0⟩ :=
  Macros.pair code registers view left right

-- A cut only removes transitions; it cannot change a retained finite run.
example (p : Program (Fin 4) Nat) (allowed : Fin 4 → Bool)
    (before after : State (Fin 4) Nat) (n : Nat)
    (run : PartialRun.advance (step (p.guardRegisters allowed)) before n = some after) :
    PartialRun.advance (step p) before n = some after := advance_guardRegisters run

-- No particular register file or control graph is needed: each edge preserves
-- the sum of the remaining fuel and the code of the current point.
example (w : Nat) : w = Cantor.pair (Cantor.unpair w).1 (Cantor.unpair w).2 := by
  have edge (n x y : Nat) :
      n + 1 + Cantor.pair x y =
        n + Cantor.pair (Cantor.advance (x, y)).1 (Cantor.advance (x, y)).2 := by
    rw [Cantor.pair_advance, Nat.add_assoc, Nat.add_comm 1]
  simpa only [show Cantor.pair 0 0 = 0 from rfl, Nat.zero_add, Nat.add_zero] using
    LoopInvariant.cantor_unpair_edges Eq (fun n x y => n + Cantor.pair x y)
      (fun _ _ => rfl) (fun n y _ ih => (edge n 0 y).trans ih)
      (fun n x y _ ih => (edge n (x + 1) y).trans ih) w
