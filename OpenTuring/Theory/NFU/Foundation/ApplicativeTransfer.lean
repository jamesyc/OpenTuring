module
public import OpenTuring.Theory.NFU.Foundation.ApplicativeCoding
public import OpenTuring.Theory.NFU.Foundation.ApplicativeCS
public import OpenTuring.FirstOrder.InternalFormulaInterpretation.FiniteTheory

/-! Uniform internal transport for a literal finite stock of proved source
sentences. Each recognized source axiom is identified with its actual fixed
quotation; the ordinary applicative proof is quoted, and the generic internal
formula interpretation transports the entire possibly nonstandard refutation. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.Applicative
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.FiniteTheoryCoding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem finite_refutation (sentences : List (Sentence language))
    (proved : ∀ p ∈ sentences, withInfinityCS ⊢ p) :
    letI : Theory.Δ₁ ({p | p ∈ sentences} : Theory language) := Theory.Δ₁.ofList sentences
    Provable ({p | p ∈ sentences} : Theory language) (^⊥ : V) →
      Provable Calculus.Applicative.FirstOrder.readbackTheory (^⊥ : V) :=
  templates.finite_refutation interpretation templates_quotes sentences
    (fun p member => cs_translates (proved p member))

end OpenTuring.Theory.NFU.Foundation.Applicative
