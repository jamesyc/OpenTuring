module
import OTAxiomCheck
import OpenTuring.Arithmetic.Interpretation.TotalizedDirect

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.PA
assert_not_imported OpenTuring.Theory.NFU.FixedZF

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Interpretation

variable {Host : Language} {W A : Type}
    [Tarski.Structure Host W] [ORingStructure A]
    {P : DirectTemplates Host ℒₒᵣ} (R : P.ModelReading W A)

example (e : W) : Reads (totalized P) e (totalProject R) := reads_totalized R e

example (a : A) : totalProject R (R.embed a) = a := totalProject_embed R a

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Arithmetic.Interpretation.retraction_eval,
  `OpenTuring.Arithmetic.Interpretation.reads_totalized]
