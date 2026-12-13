module

public import ZF171.Logic.StandardHistory
public import OpenTuring.Theory.ZF.CumulativeHierarchy
public import OpenTuring.Logic.Membership.TheorySemantics
public import OpenTuring.Theory.ZF.Basic
public import ZF171.Logic.HaltingSentence

open OpenTuring.Logic.Membership

/-! Non-derivability of the positive machine sentence from physical nonhalting.
The model used for soundness has standard natural numbers. -/

@[expose] public section

namespace ZF171.Logic

open OpenTuring.Theory.ZF

theorem halts_of_provable (h : Provable H171) : ZF171.Halts := by
  let s : Nat → ZFSet.{0} := fun _ => ∅
  have ht := OpenTuring.Logic.Membership.Theory.provable_valid OpenTuring.SetTheory.Standard.memSet standardModel h s
  exact Standard.halts_of_internal ((haltFormula_eval OpenTuring.SetTheory.Standard.memSet s).mp ht)

theorem not_provable_of_nonhalting (h : ¬ ZF171.Halts) : ¬ Provable H171 :=
  fun hp => h (halts_of_provable hp)

end ZF171.Logic
