module
public import NF130.Calibration
public import NF130.Interpretation.NFModel

/-! Soundness for the literal blank-start tape, in the ambient theory. -/
@[expose] public section
namespace NF130
open OpenTuring.Theory.NF

/-- A halt produces a refutation of pure NF. -/
theorem refutation_of_halting (halted : machine.Halts) : Axiom.Derives .bot :=
  Interpretation.refutation_of_generated_two (halts_iff_generated_two.mp halted)

/-- If pure NF is consistent, the literal 130-state machine never halts. -/
theorem nonhalting_of_consistent (consistent : Consistent) : ¬ machine.Halts :=
  fun halted => consistent (refutation_of_halting halted)

end NF130
