module
import OTAxiomCheck
import OpenTuring.Calculus.Applicative.FirstOrder.ReadbackModels
import OpenTuring.Calculus.Applicative.FirstOrder.BooleanTerms
import OpenTuring.Calculus.Applicative.FirstOrder.Herbrand

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.Theory.ZF.Axioms OpenTuring.RegisterMachine.Basic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Calculus.Applicative.FirstOrder
open OpenTuring.FirstOrder.InternalProof

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (clause : Clause) {q : V}
    (h : OpenTuring.FirstOrder.InternalHerbrand.Instance language (neg language (⌜Syntax.sentence clause⌝ : V)) q) :
    ∃ arguments : Fin 4 → Bootstrapping.Term V language,
      q = ((⌜∼Syntax.body clause⌝ : Bootstrapping.Semiformula V language 4).subst arguments).val :=
  instance_arguments clause h

example {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (proof : Provable readbackTheory (^⊥ : V)) :
    ∃ result : V, DerivableBelow (∅ : Theory language) 0 result ∧
      ∀ q ∈ result, ∃ clause ∈ clauses,
        ∃ arguments : Fin 4 → Bootstrapping.Term V language,
          q = ((⌜∼Syntax.body clause⌝ : Bootstrapping.Semiformula V language 4).subst arguments).val :=
  herbrand_instances_of_refutation proof

run_cmd OTAxiomCheck.check .subset OTAxiomCheck.standard [
  ``OpenTuring.Calculus.Applicative.FirstOrder.reconstruct,
  ``OpenTuring.Calculus.Applicative.FirstOrder.coreTheory_models_iff,
  ``OpenTuring.Calculus.Applicative.FirstOrder.readbackTheory_models_iff,
  ``OpenTuring.Calculus.Applicative.FirstOrder.Quotient.local_readback,
  ``OpenTuring.Calculus.Applicative.BooleanTester.exists_of_split_with_values,
  ``OpenTuring.Calculus.Applicative.FirstOrder.herbrand_instances_of_refutation,
  ``OpenTuring.Calculus.Applicative.FirstOrder.core_herbrand_instances_of_refutation,
  ``OpenTuring.FirstOrder.InternalHerbrand.four_witnesses]
