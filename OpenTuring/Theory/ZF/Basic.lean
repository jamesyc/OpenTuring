module
public import OpenTuring.Logic.Membership.SigmaReading
public import OpenTuring.Theory.ZF.Axioms

open OpenTuring.Logic.Membership

/-! Arithmetic terms and arithmetic soundness for first-order ZF. -/

@[expose] public section

namespace OpenTuring.Theory.ZF

open OpenTuring.Logic.FirstOrder
universe u

abbrev RepresentsArithmetic := sigmaReading.{u}.Represents Axiom

abbrev ArithmeticSigma1Sound := sigmaReading.{u}.Sound Axiom

end OpenTuring.Theory.ZF
