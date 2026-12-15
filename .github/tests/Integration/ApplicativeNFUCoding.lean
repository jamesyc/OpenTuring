module
import OTAxiomCheck
import OpenTuring.Theory.NFU.Foundation.ApplicativeCoding
import OpenTuring.FirstOrder.InternalFormulaInterpretation.Proofs

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.ZF.Axioms
  OpenTuring.Theory.NFU.Preparation OpenTuring.RegisterMachine.Basic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace ApplicativeNFUCodingConsumer
open OpenTuring.Theory.NFU.Foundation

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {n : Nat} (formula : Semisentence language n) :
    Applicative.translateCode (⌜formula⌝ : V) = ⌜Applicative.interpretation.translate formula⌝ :=
  Applicative.translateCode_quote_closed formula

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (source : Theory language) [source.Δ₁]
    (target : Theory OpenTuring.Calculus.Applicative.FirstOrder.language) [target.Δ₁]
    (axioms : ∀ p : V, p ∈ source.Δ₁Class → Provable target (Applicative.translateCode p))
    (proof : Provable source (^⊥ : V)) : Provable target (^⊥ : V) :=
  Applicative.templates.refutation axioms proof

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NFU.Foundation.Applicative.template_defined,
  `OpenTuring.Theory.NFU.Foundation.Applicative.templates,
  `OpenTuring.Theory.NFU.Foundation.Applicative.templates_quotes,
  `OpenTuring.Theory.NFU.Foundation.Applicative.translateCode_definable,
  `OpenTuring.Theory.NFU.Foundation.Applicative.translateCode_quote_closed]

end ApplicativeNFUCodingConsumer
