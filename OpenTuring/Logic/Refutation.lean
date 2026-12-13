module
public import Foundation.FirstOrder.Incompleteness.StandardProvability
@[expose] public section

namespace OpenTuring.Logic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping

variable (T : ArithmeticTheory) [T.Δ₁]

/-- If every internal refutation forces an event, its absence makes Con(T)
true in this arithmetic model, including when its proof codes are nonstandard. -/
theorem models_consistency_of_refutation_implies {M : Type*} [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {event : Prop}
    (forces : Bootstrapping.Provable T (^⊥ : M) → event) (absent : ¬event) :
    T.standardProvability.con.Evalb (![] : Fin 0 → M) := by
  simpa [ProvabilityAbstraction.Provability.con, standardProvability_def,
    Function.comp_def, Sentence.quote_falsum] using mt forces absent

/-- A source claim is impossible if its proof would yield a proof of Con(T)
in the consistent arithmetic theory T. The source proof system is arbitrary. -/
theorem unprovable_of_consistency_transfer [𝗜𝚺₁ ⪯ T] [Consistent T] {claim : Prop}
    (transfer : claim → T ⊢ T.standardProvability.con) : ¬claim :=
  mt transfer (ProvabilityAbstraction.con_unprovable (𝔅 := T.standardProvability))

end OpenTuring.Logic
