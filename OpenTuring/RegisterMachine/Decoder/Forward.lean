module

public import OpenTuring.RegisterMachine.Decoder.Soundness
public import OpenTuring.Machine.Simulation.Forward

/-! Finite decoder simulation for programs whose undefined transitions may
serve as deliberate cut points rather than physical machine halts. -/
@[expose] public section
namespace OpenTuring.RegisterMachine

variable {Reg : Type u} {Label : Type v} {C : Type w} [DecidableEq Reg]

/-- A decoder only needs to accept instructions that actually take a source
step when lifting a finite source run. Its terminal routine is not invoked. -/
theorem DecoderStepSoundness.forwardSimulation
    {accepts : Label → Instruction Reg Label → Prop} (program : Program Reg Label)
    {target : C → Option C} {frame : State Reg Label → C → Prop}
    (checked : ∀ s t, step program s = some t → accepts s.pc (program s.pc))
    (sound : DecoderStepSoundness accepts target frame) :
    OpenTuring.Machine.Simulation.ForwardSimulation (step program) target frame where
  advance := fun {s t _} represented next =>
    sound.reaches represented next (checked s t next)

/-- The terminal routine is not used when lifting a finite prefix. -/
theorem DecoderSoundness.forwardSimulation
    {accepts : Label → Instruction Reg Label → Prop} (program : Program Reg Label)
    {target : C → Option C} {frame : State Reg Label → C → Prop}
    (checked : ∀ s t, step program s = some t → accepts s.pc (program s.pc))
    (sound : DecoderSoundness accepts target frame) :
    OpenTuring.Machine.Simulation.ForwardSimulation (step program) target frame :=
  sound.steps.forwardSimulation program checked

end OpenTuring.RegisterMachine
