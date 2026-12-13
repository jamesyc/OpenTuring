module
public import Berkeley_279.Machine.Literal
public import Berkeley_279.Theory.Soundness
public import OpenTuring.Logic.PackedHaltingFormula
public import OpenTuring.Machine.Packed
public import OpenTuring.Machine.Simulation

open OpenTuring.Logic.Membership
@[expose] public section

namespace Berkeley_279
open OpenTuring.Logic.FirstOrder
open OpenTuring.Machine.Packed

/-- The shared sentence generator applied to the exact supplied 279-state table. -/
def haltingSentence : Formula := UncheckedSetFormula.packedBlankHalting Machine.machine

theorem haltingSentence_closed : Closed haltingSentence :=
  UncheckedSetFormula.packedHalting_closed Machine.machine 0

/-- Exact literal-machine consistency calibration required by the intended
independence proof. This is a proposition to prove, not an assumed axiom. -/
def MachineConsistencyGoal : Prop :=
  (¬OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Machine.machine) blank) ↔ Theory.Consistent

/-- The requested two-hypothesis conclusion, proved by `exactClaim` in
`Berkeley_279.Proof.Independence`. -/
def IndependenceChallenge : Prop :=
  (Theory.Consistent → ¬OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Machine.machine) blank ∧
    ¬Theory.Provable (Neg haltingSentence)) ∧
  (Theory.ArithmeticSigma1Sound → ¬Theory.Provable haltingSentence ∧
    ¬Theory.Provable (Neg haltingSentence))

-- Preserve the original statement's unqualified arithmetic syntax.
export OpenTuring.Arithmetic.Syntax (SigmaFormula SigmaFormula.value)

end Berkeley_279
