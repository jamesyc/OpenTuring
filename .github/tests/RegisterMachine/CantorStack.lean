module
import OpenTuring.RegisterMachine.CantorStack.Postfix
import OpenTuring.RegisterMachine.CantorStack.RowLoop

set_option warningAsError true
assert_not_imported OpenTuring.RegisterMachine.ModelMacros OpenTuring.RegisterMachine.ModelArithmetic

namespace CantorStackConsumer

open OpenTuring.RegisterMachine OpenTuring.RegisterMachine.Macros
open OpenTuring.RegisterMachine.CantorStack OpenTuring.RegisterMachine.CantorStack.Postfix

-- Label compression may identify sites. Here one instruction serves both
-- successor tokens, but cannot stand in for the binary operation.
private def program : Program Register Unit := fun _ => .inc 1 ()
private def label : Nat → Unit := fun _ => ()
private def twice : Script := [(.successor, 10), (.successor, 21)]
private theorem checked : Script.Code label twice 7 21 program := by decide

example : ¬ CodeAt label 7 .apply 10 program := by decide

example (r b c w top ext : Nat) :
    Walk (cold program) ⟨(), bank 0 top r b c 0 ext w⟩
      ⟨(), bank 0 (top + 2) r b c 0 ext w⟩ :=
  (script_walk (Script.code_cold checked) r b c w ext (stack := [top])
    (output := [top + 2]) (by simp) rfl).2

end CantorStackConsumer
