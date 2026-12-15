module
public import NFCS149.Controller.FileRoutes
public import NFCS149.Installation

/-! The exceptional outer-block installation in the controller's finite-file
frame. The seven-block input and eight-block output are explicit lists. -/
@[expose] public section
namespace NFCS149.Controller
open OpenTuring.Machine.Binary.Terminal

theorem file_install_W (before : List Nat) (six : before.length = 6)
    (stack padding : Nat) (paddingPositive : 0 < padding)
    (address : Nat) (base : Int) (right : List Bool) :
    ∃ k, 0 < k ∧ machine.steps k
      (fileIssued 24 address base padding (before ++ [stack + 1]) right).toConfig =
      (fileEntry 25 0 address base padding (before ++ [stack, 0]) right).toConfig := by
  cases padding with
  | zero => omega
  | succ padding =>
      obtain ⟨bit, rest, contents⟩ := cells_nonempty address
      have target := fileEntry_zero 25 address base (padding + 1) (before ++ [stack, 0])
        right bit rest contents
      have run := Installation.install_W before six stack padding bit (rest ++ right) (base - 1)
      have position : base - 1 + 1 = base := by omega
      unfold fileEntry
      erw [target]
      simpa only [fileIssued, OpenTuring.RegisterMachine.UnaryController.fileIssued, contents, List.cons_append, position] using run

end NFCS149.Controller
