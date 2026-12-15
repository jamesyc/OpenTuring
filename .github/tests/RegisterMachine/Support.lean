module
import OpenTuring.RegisterMachine.Support

set_option warningAsError true
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Theory.NF.Axioms
  OpenTuring.Theory.ZF.Axioms

open OpenTuring.RegisterMachine

-- The positive edge of a known-zero test has no reachable support obligation.
private def program : Program (Fin 2) (Fin 3) := fun pc =>
  match pc.val with
  | 0 => .decNZ 0 1 2
  | 1 => .inc 1 2
  | _ => .halt

private def mask (_ : Fin 3) (r : Fin 2) : Bool := r == 1

private theorem certified (pc : Fin 3) : (program pc).Supports mask pc := by
  apply Instruction.checkSupport_sound
  revert pc
  decide

example (before after : State (Fin 2) (Fin 3))
    (known : Supported (mask before.pc) before.regs)
    (transition : step program before = some after) :
    Supported (mask after.pc) after.regs :=
  support_step program mask certified known transition

example (registers : Fin 2 → Nat) (known : Supported (mask 0) registers) :
    registers 0 = 0 := known 0 rfl

-- A client can choose a sentinel and carrier with no arithmetic structure.
example {V : Type u} (empty v : V) (store : Fin 2 → V)
    (known : SupportedValue empty (mask 0) store) :
    SupportedValue empty (mask 0) (OpenTuring.Store.set store 1 v) :=
  known.update_allowed 1 v rfl

example (store : Fin 2 → Nat) (known : Supported (mask 0) store) :
    SupportedValue 0 (mask 0) store := known
