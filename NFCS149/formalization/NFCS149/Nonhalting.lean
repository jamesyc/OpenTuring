module
public import NFCS149.Calibration
public import NFCS149.Interpretation.NFModel

/-! Literal-machine nonhalting from consistency of the exact NF+CS theory.
This external consistency implication uses the complete standard-natural
machine calibration and the independently derived NF+CS interpretation. -/
@[expose] public section
namespace NFCS149

/-- Consistency of NF plus Cantorian Sets excludes a halt of the literal
149-state machine from its actual all-blank initial tape. -/
theorem nonhalting_of_consistent
    (consistent : OpenTuring.Logic.Membership.Theory.Consistent OpenTuring.Theory.NF.withCS) :
    ¬machine.Halts := fun halted =>
  Interpretation.generated_ne_two_of_consistent consistent (halts_iff_generated_two.mp halted)

/-- A literal halt entails an actual refutation in the displayed NF+CS proof
calculus. This is an external existence implication, without an asserted
PA proof of a transformation of arbitrary coded refutations. -/
theorem refutation_of_halting (halted : machine.Halts) :
    OpenTuring.Logic.Membership.Theory.Derives OpenTuring.Theory.NF.withCS .bot :=
  Interpretation.refutation_of_generated_two (halts_iff_generated_two.mp halted)

end NFCS149
