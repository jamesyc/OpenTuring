module
import OTAxiomCheck
import OpenTuring.Theory.NFU.Foundation.Completeness

set_option warningAsError true
assert_not_imported OpenTuring.SetTheory.Cantorian.Basic
assert_not_imported OpenTuring.Theory.NFU.Infinity
assert_not_imported OpenTuring.Theory.NF.PA

open FFL FFL.FirstOrder
open OpenTuring.Theory.NFU
open OpenTuring.Theory.NFU.Foundation

example {p : OpenTuring.Theory.NFU.Formula} (member : Axiom p) :
    ofFormula p (axiom_closed member) ∈ theory := axiom_mem member

example {p : OpenTuring.Theory.NFU.Formula} (closed : p.Closed)
    (valid : ∀(V : Type) (S : V → Prop) (E : V → V → Prop), Nonempty V →
      SetModel S E → ∀env : Nat → V, p.eval S E env) : theory ⊢ ofFormula p closed :=
  complete closed valid

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [`OpenTuring.Theory.NFU.Foundation.complete]
