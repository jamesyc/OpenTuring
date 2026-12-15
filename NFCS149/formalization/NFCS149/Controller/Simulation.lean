module
public import NFCS149.Controller.Routes
public import OpenTuring.RegisterMachine.Tape.UnaryController.Simulation

@[expose] public section
namespace NFCS149.Controller
open OpenTuring.RegisterMachine OpenTuring.Machine.Binary.Terminal
variable {Label : Type u} [DecidableEq Label]

abbrev finish := OpenTuring.RegisterMachine.UnaryController.finish (N := 149) (R := 8) (Label := Label)
abbrev SelectorCorrect := OpenTuring.RegisterMachine.UnaryController.SelectorCorrect (Label := Label) hardware
abbrev Wiring := OpenTuring.RegisterMachine.UnaryController.Wiring (Label := Label) machine cells hardware 25 (by decide : 0 < 50)
abbrev frame := OpenTuring.RegisterMachine.UnaryController.frame (R := 8) (Label := Label) machine cells
theorem frame_active {program : Program (Fin 8) Label} {words : Label → Fin 149 × Nat}
    {mask : Label → Fin 8 → Bool}
    {s : State (Fin 8) Label} {c : Config 149} (represented : frame program words mask s c) : ¬c.IsHalted :=
  OpenTuring.RegisterMachine.UnaryController.frame_active represented

namespace Wiring
theorem decoderSoundness {program : Program (Fin 8) Label} {words : Label → Fin 149 × Nat}
    {mask : Label → Fin 8 → Bool}
    (wired : Wiring program words mask) :
    DecoderSoundness (fun pc instruction => program pc = instruction)
      (runningStep machine) (frame program words mask) :=
  OpenTuring.RegisterMachine.UnaryController.Wiring.decoderSoundness (by decide : 0 < 50) Arithmetic.handoff cells_length wired

theorem segmentSimulation {program : Program (Fin 8) Label} {words : Label → Fin 149 × Nat}
    {mask : Label → Fin 8 → Bool}
    (wired : Wiring program words mask) :
    OpenTuring.Machine.Simulation.SegmentSimulation (step program)
      (runningStep machine) (frame program words mask) :=
  OpenTuring.RegisterMachine.UnaryController.Wiring.segmentSimulation (by decide : 0 < 50) Arithmetic.handoff cells_length wired

theorem haltsFrom_iff {program : Program (Fin 8) Label} {words : Label → Fin 149 × Nat}
    {mask : Label → Fin 8 → Bool}
    (wired : Wiring program words mask) {s : State (Fin 8) Label} {c : Config 149}
    (represented : frame program words mask s c) :
    machine.HaltsFrom c ↔ OpenTuring.PartialRun.Halts (step program) s :=
  OpenTuring.RegisterMachine.UnaryController.Wiring.haltsFrom_iff (by decide : 0 < 50) Arithmetic.handoff cells_length wired represented
end Wiring

end NFCS149.Controller
