module
import OTAxiomCheck
import OpenTuring.Theory.NFU.Foundation.ApplicativeCS

set_option warningAsError true
assert_not_imported OpenTuring.RegisterMachine.Basic

open FFL FFL.FirstOrder
open OpenTuring.Theory.NFU.Foundation

example {p : Sentence language} (proved : withInfinityCS ⊢ p) :
    OpenTuring.Calculus.Applicative.FirstOrder.readbackTheory ⊢ Applicative.interpretation.translate p :=
  Applicative.cs_translates proved

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NFU.Foundation.Applicative.Core.models_cs,
  `OpenTuring.Theory.NFU.Foundation.Applicative.cs_translates]
