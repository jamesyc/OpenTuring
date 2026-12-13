module

public import OpenTuring.Machine.Binary.Zipper
public import ZF171.Machine

/-! The shared executable tape specialized to the literal machine. -/

@[expose] public section

namespace ZF171

abbrev Zipper := OpenTuring.Machine.Binary.Zipper (Fin 171)

def Zipper.project (z : ZF171.Zipper) : Configuration (Fin 171) :=
  let c := OpenTuring.Machine.Binary.Zipper.project z
  ⟨c.state, c.tape⟩

def Zipper.applyAction (z : ZF171.Zipper) (a : Action (Fin 171)) : ZF171.Zipper :=
  OpenTuring.Machine.Binary.Zipper.applyAction z ⟨a.write, .ofTape a.direction, a.next⟩

def Zipper.step (z : ZF171.Zipper) : Option ZF171.Zipper :=
  OpenTuring.Machine.Binary.Zipper.step (Transition.toBinary table) z

theorem Zipper.step_project (z : ZF171.Zipper) :
    (ZF171.Zipper.step z).map ZF171.Zipper.project = ZF171.step table (ZF171.Zipper.project z) := by
  let published (c : OpenTuring.Machine.Binary.Configuration (Fin 171)) : Configuration (Fin 171) :=
    ⟨c.state, c.tape⟩
  have h := congrArg (Option.map published)
    (OpenTuring.Machine.Binary.Zipper.step_project (Transition.toBinary table) z)
  have k := congrArg (Option.map published) (step_toBinary table (ZF171.Zipper.project z))
  have roundtrip (c : Configuration (Fin 171)) : published c.toBinary = c := by
    cases c
    rfl
  change (OpenTuring.Machine.Binary.Zipper.step (Transition.toBinary table) z).map
    (fun w => published (OpenTuring.Machine.Binary.Zipper.project w)) = _
  simpa [Option.map_map, Function.comp_def, roundtrip] using h.trans k.symm

def zrun (z : ZF171.Zipper) : Nat → Option ZF171.Zipper :=
  OpenTuring.PartialRun.advance ZF171.Zipper.step z

theorem zrun_projects (z : ZF171.Zipper) (k : Nat) :
    (zrun z k).map ZF171.Zipper.project = execute table (ZF171.Zipper.project z) k := by
  rw [execute_eq_advance]
  exact OpenTuring.PartialRun.advance_map ZF171.Zipper.project ZF171.Zipper.step_project z k

def blankZipper : ZF171.Zipper := OpenTuring.Machine.Binary.Zipper.blank 0

theorem blank_projects : ZF171.Zipper.project blankZipper = initial := rfl

end ZF171
