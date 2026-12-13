module
public import OpenTuring.Calculus.SevenHead.Gate.Assignments
public import OpenTuring.Calculus.SevenHead.Generic.Codes

@[expose] public section
namespace OpenTuring.Calculus.SevenHead
open OpenTuring.Calculus.SevenHead.Codes

def natCodes : Generic.Codes Nat where
  imp := impCode
  mem := memCode
  eq := eqCode
  all := allCode
  bot := 1

end OpenTuring.Calculus.SevenHead

namespace OpenTuring.Calculus.SevenHead.Codes

/-- Appendix A's gate instantiated with the machine's natural-number codes. -/
def negativeMatrixGateCode (matrix target source : Nat) : Nat :=
  OpenTuring.Calculus.SevenHead.natCodes.bundle source target matrix

end OpenTuring.Calculus.SevenHead.Codes
