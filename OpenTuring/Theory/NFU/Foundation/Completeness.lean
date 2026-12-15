module
public import OpenTuring.Theory.NFU.Foundation.Theory
public import Foundation.FirstOrder.LK.Completeness.CounterModel

/-! Completeness is used to obtain actual ordinary source derivations.
This theorem makes no claim about translating arbitrary nonstandard proof
codes; a finite stock of resulting proofs can be quoted separately. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation
open FFL FFL.FirstOrder

theorem complete {p : NFU.Formula} (closed : p.Closed)
    (valid : ∀(V : Type) (S : V → Prop) (E : V → V → Prop), Nonempty V →
      NFU.SetModel S E → ∀env : Nat → V, p.eval S E env) :
    theory ⊢ ofFormula p closed := by
  apply Theory.Proof.complete_on_eq_models
  intro V inhabited ambient equality axioms
  let := inhabited
  let := ambient
  let := equality
  exact (ofFormula_models p closed (fun _ => Classical.choice inhabited)).mpr
    (valid V (setPredicate ambient) (membership ambient) inhabited (models_theory_iff.mp axioms) _)

end OpenTuring.Theory.NFU.Foundation
