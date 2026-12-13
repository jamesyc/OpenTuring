module
public import OpenTuring.Logic.Membership.SigmaReading
public import OpenTuring.Theory.I3.ZF
public import OpenTuring.Theory.I3.ZFC

open OpenTuring.Logic.Membership
@[expose] public section

open OpenTuring.Theory.I3

namespace OpenTuring.Theory.I3

open OpenTuring.Logic.FirstOrder
universe u

abbrev RepresentsArithmetic := sigmaReading.{u}.Represents ZFCI3Axiom

abbrev ArithmeticSigma1Sound := sigmaReading.{u}.Sound ZFCI3Axiom

end OpenTuring.Theory.I3
