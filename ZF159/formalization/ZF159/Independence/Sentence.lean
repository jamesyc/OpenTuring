module

public import ZF159.Machine.Table
public import OpenTuring.Machine.Binary.Terminal.Projection
public import OpenTuring.SetTheory.BinaryHalting
public import OpenTuring.Theory.ZF.CumulativeHierarchy
public import OpenTuring.Logic.Membership.TheorySemantics

@[expose] public section
namespace ZF159
open OpenTuring.Logic.Membership OpenTuring.Logic.Membership.UncheckedSetFormula
open OpenTuring.SetTheory.Arithmetic OpenTuring.SetTheory.Standard OpenTuring.Theory.ZF

/-- The blank-tape halting sentence in the language of membership. -/
def H159 : Formula := finBinaryHalting machine.partialTable 0

theorem closed : Closed H159 := finBinaryHalting_closed machine.partialTable 0

/-- In arbitrary structures the history is internal, including its length. -/
theorem reads_history {V : Type u} (E : V → V → Prop) (s : Nat → V) :
    eval E H159 s ↔ HaltingHistory E (BinaryStep E Fin.val machine.partialTable)
      (BlankStart E 0) (MissingBinaryRow E Fin.val machine.partialTable) :=
  eval_finBinaryHalting machine.partialTable 0 E s

theorem standard_iff (s : Nat → ZFSet.{0}) : eval memSet H159 s ↔ machine.Halts :=
  (eval_finBinaryHalting_iff_halts machine.partialTable 0 s).trans
    machine.halts_iff_partialTable.symm

theorem halts_of_provable (hp : Provable H159) : machine.Halts :=
  (standard_iff (fun _ => ∅)).mp (Theory.provable_valid memSet standardModel hp _)

end ZF159
