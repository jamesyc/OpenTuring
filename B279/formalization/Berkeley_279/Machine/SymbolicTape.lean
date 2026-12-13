/- Adapted from I3-276 at OpenTuring commit ef71a41a8fa406b5a0379bd6edfa68f98d7cc468.
   Original project license and notices are preserved in the package. -/
module
public import Berkeley_279.Machine.UnaryScans
public import OpenTuring.Machine.Tape.SymbolicRun
@[expose] public section

namespace Berkeley_279.Native

open Berkeley_279.Machine
open OpenTuring.Machine.Tape

export OpenTuring.Machine.Tape (Atom WordConfig pack takeOne takeOne_sound)

abbrev Realizes := OpenTuring.Machine.Tape.Realizes mirrorMachine
abbrev moveBit := OpenTuring.Machine.Tape.moveBit mirrorMachine
abbrev moveBit_sound := @OpenTuring.Machine.Tape.moveBit_sound _ mirrorMachine
abbrev symStep := OpenTuring.Machine.Tape.symStep mirrorMachine straightRows [5]

@[simp] theorem symStep_bit {q dir rear b rest} (bound : q < mirrorMachine.workingStates) :
    symStep ⟨q, dir, rear, .bit b :: rest⟩ = some (moveBit q dir rear b rest) := by
  simp [symStep, OpenTuring.Machine.Tape.symStep, bound]

theorem symStep_sound {c t : WordConfig} (ok : symStep c = some t) : Realizes c t :=
  OpenTuring.Machine.Tape.symStep_sound (carryTicks := fun _ => 5) straight_slide
    (fun listed => by
      obtain rfl := List.mem_singleton.mp listed
      exact carry_slide) ok

end Berkeley_279.Native
