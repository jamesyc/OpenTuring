module
public import OpenTuring.Logic.Membership.ArithmeticSoundness
public import OpenTuring.SetTheory.Arithmetic.SigmaEvaluation

open OpenTuring.Logic.Membership
@[expose] public section
open OpenTuring.Arithmetic.Syntax

namespace OpenTuring.Logic.FirstOrder

/-- Standard and internal readings of the shared restricted arithmetic language. -/
def sigmaReading : OpenTuring.Logic.Membership.ArithmeticReading SigmaFormula :=
  ArithmeticReading.ofDomain (fun p => p.bound 0) SigmaFormula.value
    OpenTuring.SetTheory.Arithmetic.NatObject (fun p => p.internalEval)

/-- Soundness for the restricted arithmetic reading rules out a deduction of
falsity in any membership theory. No set-theory axiom is needed. -/
theorem sigmaReading.consistent_of_soundness (T : OpenTuring.Logic.Membership.Theory)
    (sound : sigmaReading.Sound T) : T.Consistent := by
  intro contradiction
  let phi : SigmaFormula := .exists_ (.atom (.var 0) (.var 0) true false)
  have bounded : phi.bound 0 := ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩
  have represents : sigmaReading.Represents T phi .bot := by
    refine ⟨True.intro, ?_⟩
    intro V mem _ _ s env
    constructor
    · exact False.elim
    · rintro ⟨x, _, a, b, ⟨_, ha⟩, ⟨_, hb⟩, unequal⟩
      exact unequal (ha.trans hb.symm)
  have impossible := sound phi bounded .bot represents contradiction (fun _ => 0)
  change phi.value (fun _ => 0) at impossible
  simp [phi, SigmaFormula.value, ArithTerm.value] at impossible

end OpenTuring.Logic.FirstOrder
