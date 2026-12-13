module
public import Berkeley_279.Proof.ArithmeticAdmission
public import Berkeley_279.Proof.ArithmeticForcing

open OpenTuring.Logic.Membership
@[expose] public section

namespace Berkeley_279

/-- Internal refutations of the concrete arithmetic theory force the literal
machine's halting clock in every model of PA. -/
theorem ArithmeticCalibration.forces : InternalRefutationForcesHalting ArithmeticCalibration.T :=
  ArithmeticCalibration.forces_of_liftZF ArithmeticCalibration.liftZF

/-- Conditional independence for the exact 279-state machine and ZF plus
the explicitly specified Berkeley axiom. -/
theorem exactClaim : IndependenceChallenge :=
  exactClaim_of_absorb_and_forces ArithmeticCalibration.T
    ArithmeticCalibration.absorb ArithmeticCalibration.forces

theorem nonhalting_unprovable (consistent : Theory.Consistent) :
    ¬Theory.Provable (OpenTuring.Logic.Membership.Neg haltingSentence) :=
  (exactClaim.1 consistent).2

end Berkeley_279
