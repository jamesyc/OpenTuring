module
public import I3_276.Statement
public import I3_276.Proof.InternalArithmetic
public import OpenTuring.Theory.I3.Refutation

open OpenTuring.Logic.Membership
@[expose] public section

open OpenTuring.Theory.I3

open I3_276.Shared

open OpenTuring

namespace I3_276

open OpenTuring.Logic.FirstOrder
open OpenTuring.Calibration
open FFL.FirstOrder.Arithmetic

/-- In each PA model the collapse of the coded ground algebra yields a
halting computation of the exact 276-state clock within that same model. -/
def CodedCollapseAccepted : Prop :=
  OpenTuring.Theory.I3.CollapseForces (Arithmetic.Machine.haltsDef machine).val

/-- If an internal refutation forces an accepted computation, the concrete
nonhalting sentence implies the upstream arithmetized consistency assertion. -/
theorem nonhalting_implies_consistency_of_coded_completeness
    (complete : CodedCollapseAccepted) :
    ZFCI3Provable (.imp (Neg haltingSentence) (readArithmetic arithmeticTheory.standardProvability.con)) :=
  OpenTuring.Theory.I3.consistency_implication_of_collapse haltingSentence_reads_clock complete

theorem nonhalting_unprovable_of_coded_completeness (complete : CodedCollapseAccepted)
    (consistent : ZFCI3Consistent) : ¬ ZFCI3Provable (Neg haltingSentence) :=
  OpenTuring.Theory.I3.unprovable_neg_of_consistency_implication
    (nonhalting_implies_consistency_of_coded_completeness complete) consistent

end I3_276
