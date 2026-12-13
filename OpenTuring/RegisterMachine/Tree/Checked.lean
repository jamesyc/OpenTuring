module

public import OpenTuring.RegisterMachine.Tree

@[expose] public section

namespace OpenTuring.RegisterMachine.ProgramTree

universe u

variable {R : Nat} {Reg : Type u} {tree : ProgramTree R} {selected : Fin tree.size → Bool}

/-- Successful resolution of the selected sites of a structured program. -/
structure Checked (tree : ProgramTree R) (selected : Fin tree.size → Bool := fun _ => true) : Type where
  accepted : tree.resolutionError? selected = none

/-- Resolve selected sites in PC order and return either evidence or the first error. -/
def check (tree : ProgramTree R) (selected : Fin tree.size → Bool := fun _ => true) :
    Except ResolutionError (Checked tree selected) :=
  match h : tree.resolutionError? selected with
  | none => .ok ⟨h⟩
  | some error => .error error

theorem Checked.resolves (checked : Checked tree selected) (mapReg : Fin R → Reg)
    (pc : Fin tree.size) (active : selected pc = true) :
    (tree.instruction? mapReg pc.val).isSome = true := by
  have valid := ((tree.resolutionError?_eq_none_iff selected).mp checked.accepted).2 pc active
  unfold instruction? at valid ⊢
  cases site : tree.nthSite pc.val with
  | none => simp [site] at valid
  | some value =>
    simp only [site, Option.bind_some] at valid ⊢
    rw [resolveSite_map tree mapReg]
    simpa using valid

/-- Read a checked instruction. There is no fallback instruction in this interface. -/
def Checked.instruction (checked : Checked tree selected) (mapReg : Fin R → Reg)
    (pc : {pc : Fin tree.size // selected pc = true}) : Instruction Reg (Fin tree.size) :=
  (tree.instruction? mapReg pc.val.val).get (checked.resolves mapReg pc.val pc.property)

theorem Checked.instruction_resolves (checked : Checked tree selected) (mapReg : Fin R → Reg)
    (pc : {pc : Fin tree.size // selected pc = true}) :
    tree.instruction? mapReg pc.val.val = some (checked.instruction mapReg pc) := by
  exact (Option.some_get (checked.resolves mapReg pc.val pc.property)).symm

/-- A fully checked tree exposes a total program on its complete label domain. -/
def Checked.program (checked : Checked tree) (mapReg : Fin R → Reg) : Program Reg (Fin tree.size) :=
  fun pc => checked.instruction mapReg ⟨pc, rfl⟩

theorem Checked.program_resolves (checked : Checked tree) (mapReg : Fin R → Reg)
    (pc : Fin tree.size) : tree.instruction? mapReg pc.val = some (checked.program mapReg pc) :=
  checked.instruction_resolves mapReg ⟨pc, rfl⟩

/-- A checked selected set suffices for a run that remains in that set. The caller
explicitly chooses how the separate totalized program behaves outside it. -/
structure CheckedFrom [DecidableEq Reg] (tree : ProgramTree R) (selected : Fin tree.size → Bool)
    (mapReg : Fin R → Reg) (fallback : Program Reg (Fin tree.size))
    (entry : Fin tree.size) extends Checked tree selected where
  initial : selected entry = true
  closed : ∀ {before after : State Reg (Fin tree.size)}, selected before.pc = true →
    step (tree.programWithFallback mapReg fallback) before = some after → selected after.pc = true

theorem CheckedFrom.run_resolves [DecidableEq Reg] {mapReg : Fin R → Reg}
    {fallback : Program Reg (Fin tree.size)} {entry : Fin tree.size}
    (checked : CheckedFrom tree selected mapReg fallback entry) (regs : Reg → Nat)
    {n : Nat} {finish : State Reg (Fin tree.size)}
    (ran : OpenTuring.PartialRun.advance (OpenTuring.RegisterMachine.step (tree.programWithFallback mapReg fallback)) ⟨entry, regs⟩ n = some finish) :
    tree.instruction? mapReg finish.pc.val = some (tree.programWithFallback mapReg fallback finish.pc) := by
  have active : selected finish.pc = true :=
    OpenTuring.PartialRun.invariant (P := fun state => selected state.pc = true)
      checked.closed checked.initial ran
  exact instruction?_of_checked checked.accepted mapReg finish.pc active fallback

end OpenTuring.RegisterMachine.ProgramTree
