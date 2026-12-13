module

public import OpenTuring.SetTheory.BinaryHalting
public import ZF171.Logic.HaltingSentence
public import ZF171.Zipper

open OpenTuring.Logic.Membership

/-! The model-internal halting predicate implies halting of the published
blank-tape machine in the standard cumulative hierarchy. -/

@[expose] public section

namespace ZF171.Logic.Standard

open OpenTuring.Theory.ZF OpenTuring.SetTheory.Standard

/-- Every internally accepted history yields a finite genuine run. -/
theorem halts_of_internal (h : RunSemantics.InternalHalts memSet) : Halts := by
  let s : Nat → ZFSet.{0} := fun _ => ∅
  obtain ⟨n, runNone⟩ := (eval_finBinaryHalting_iff_halts (Transition.toBinary table) 0 s).mp
    ((haltFormula_eval memSet s).mpr h)
  have project := zrun_projects blankZipper n
  change zrun blankZipper n = none at runNone
  rw [runNone, Option.map_none, blank_projects] at project
  exact ⟨n, project.symm⟩

end ZF171.Logic.Standard
