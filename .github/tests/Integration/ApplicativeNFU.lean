module
import OTAxiomCheck
import OpenTuring.Theory.NFU.Foundation.ApplicativeProofs

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NFU.Foundation.InfinityCS
  OpenTuring.Theory.NFU.ApplicativeCantorian
  OpenTuring.Calculus.Applicative.FirstOrder.ReadbackModels
  OpenTuring.RegisterMachine.Basic

open FFL FFL.FirstOrder
open OpenTuring.Theory.NFU.Foundation

example {p : Sentence language} (proved : withInfinity theory ⊢ p) :
    OpenTuring.Calculus.Applicative.FirstOrder.coreTheory ⊢ Applicative.interpretation.translate p :=
  Applicative.core_translates proved

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NFU.Foundation.Applicative.Core.semantics,
  `OpenTuring.Theory.NFU.Foundation.Applicative.Core.models_infinity,
  `OpenTuring.Theory.NFU.Foundation.Applicative.core_translates]
