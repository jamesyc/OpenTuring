module
import OTAxiomCheck
import OpenTuring.Theory.NFU.Foundation.InfinityCS
import OpenTuring.Theory.NFU.Foundation.Coding
import OpenTuring.Theory.NFU.Foundation.Primrec

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.PA
assert_not_imported OpenTuring.Theory.NFU.FixedZF

open FFL FFL.FirstOrder
open OpenTuring.Theory.NFU
open OpenTuring.Theory.NFU.Foundation

example : language.LORDefinable := inferInstance
example : language.Primcodable := inferInstance

example {V : Type} [Nonempty V] [ambient : Tarski.Structure language V]
    [Tarski.Structure.Eq language V] :
    V↓[language] ⊧* withInfinityCS ↔
      SetModel (setPredicate ambient) (membership ambient) ∧
        OpenTuring.SetTheory.Membership.AdjunctionInfinity (membership ambient) ∧
          OpenTuring.SetTheory.Cantorian.Axiom (membership ambient) := models_withInfinityCS_iff

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [`OpenTuring.Theory.NFU.Foundation.withInfinityCS_complete]
