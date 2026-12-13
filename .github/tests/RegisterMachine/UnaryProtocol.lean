module
import OpenTuring.RegisterMachine.Tape.UnaryProtocol

set_option warningAsError true in
assert_not_imported OpenTuring.RegisterMachine.ModelArithmetic

open OpenTuring.RegisterMachine.UnaryProtocol

private def scanRows : Rows Nat
  | q, false => ⟨false, .left, some (q - 1)⟩
  | q, true => ⟨true, .left, some q⟩

example : ∃ n, 0 < n ∧ replay scanRows n (frame 2 4 ([true, false, true], false, [])) =
    frame 0 1 ([], true, [false, true, false]) :=
  chainScan scanRows id 2 (fun _ _ _ => rfl) (fun _ _ _ => rfl) [0] (by decide)
    [] [] true 4
