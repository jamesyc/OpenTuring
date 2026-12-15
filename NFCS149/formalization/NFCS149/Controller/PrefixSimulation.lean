module
public import NFCS149.Controller.Simulation
public import OpenTuring.RegisterMachine.Tape.UnaryController.Prefix

/-! The NF installation keeps seven physical blocks until the outer register
is installed. The shared prefix proof only lifts finite runs at this cut. -/
@[expose] public section
namespace NFCS149.Controller.Prefix
open OpenTuring.RegisterMachine OpenTuring.Machine.Binary.Terminal
variable {Label : Type u} [DecidableEq Label]
abbrev prefixFile := OpenTuring.RegisterMachine.UnaryController.Prefix.prefixFile (p := 7)
abbrev entry := OpenTuring.RegisterMachine.UnaryController.Prefix.entry (N := 149) (w := 50) (p := 7) cells
abbrev issued := OpenTuring.RegisterMachine.UnaryController.Prefix.issued (N := 149) (p := 7) cells
abbrev frame := OpenTuring.RegisterMachine.UnaryController.Prefix.frame (p := 7) (Label := Label) machine cells
abbrev RouteResult := OpenTuring.RegisterMachine.UnaryController.Prefix.RouteResult (p := 7) machine cells
abbrev cutProgram := OpenTuring.RegisterMachine.UnaryController.Prefix.cutProgram (p := 7) (Label := Label)
theorem route_sound : type_of% (OpenTuring.RegisterMachine.UnaryController.Prefix.route_sound (by decide : 0 < 50) Arithmetic.handoff cells_length) :=
  OpenTuring.RegisterMachine.UnaryController.Prefix.route_sound (by decide : 0 < 50) Arithmetic.handoff cells_length
/-- Lift every finite run below the installed-register cut. -/
theorem forwardSimulation {program : Program (Fin 8) Label}
    {words : Label → Fin 149 × Nat} {mask : Label → Fin 8 → Bool}
    (wired : Wiring program words mask) :
    OpenTuring.Machine.Simulation.ForwardSimulation (step (cutProgram program))
      (runningStep machine) (frame program words mask) :=
  OpenTuring.RegisterMachine.UnaryController.Prefix.forwardSimulation
    (by decide : 0 < 50) Arithmetic.handoff cells_length wired

theorem lift_finite {program : Program (Fin 8) Label} {words : Label → Fin 149 × Nat}
    {mask : Label → Fin 8 → Bool}
    (wired : Wiring program words mask) {s t : State (Fin 8) Label} {c : Config 149}
    (represented : frame program words mask s c)
    (run : ∃ n, OpenTuring.PartialRun.advance (step (cutProgram program)) s n = some t) :
    ∃ d, machine.Reaches c d ∧ frame program words mask t d :=
  OpenTuring.RegisterMachine.UnaryController.Prefix.lift_finite (by decide : 0 < 50) Arithmetic.handoff cells_length wired represented run

end NFCS149.Controller.Prefix
