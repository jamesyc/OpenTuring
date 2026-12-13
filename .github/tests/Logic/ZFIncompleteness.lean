module
import OpenTuring.Logic.Membership.SecondIncompleteness
import OpenTuring.Theory.ZF.Basic

open OpenTuring.Logic.Membership

example (h : OpenTuring.Theory.ZF.Consistent) (D : OpenTuring.Logic.DerivabilityData (Theory.deduction OpenTuring.Theory.ZF.Axiom)) :
    ¬ OpenTuring.Theory.ZF.Provable (.imp (D.box .bot) .bot) :=
  D.no_proof_of_internal_consistency h

example : OpenTuring.Arithmetic.Syntax.SigmaFormula = OpenTuring.Arithmetic.Syntax.SigmaFormula := rfl
example : OpenTuring.Logic.FirstOrder.sigmaReading = OpenTuring.Logic.FirstOrder.sigmaReading := rfl
