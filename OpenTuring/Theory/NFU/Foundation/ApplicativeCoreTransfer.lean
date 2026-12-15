module
public import OpenTuring.Theory.NFU.Foundation.ApplicativeCoding
public import OpenTuring.Theory.NFU.Foundation.ApplicativeProofs
public import OpenTuring.FirstOrder.InternalFormulaInterpretation.FiniteTheory

/-! Effective transfer of a finite NFU plus Infinity stock to the core
applicative theory. This layer does not import Cantorian Sets or readback
axioms. It is available for source theories without a Cantorian extension. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.Applicative
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem core_finite_refutation (sentences : List (Sentence language))
    (proved : ∀ p ∈ sentences, withInfinity theory ⊢ p) :
    letI : Theory.Δ₁ ({p | p ∈ sentences} : Theory language) := Theory.Δ₁.ofList sentences
    Provable ({p | p ∈ sentences} : Theory language) (^⊥ : V) →
      Provable Calculus.Applicative.FirstOrder.coreTheory (^⊥ : V) :=
  templates.finite_refutation interpretation templates_quotes sentences
    (fun p member => core_translates (proved p member))

end OpenTuring.Theory.NFU.Foundation.Applicative
