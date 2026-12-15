module
import OTAxiomCheck
import OpenTuring.Theory.NF.FiniteAxioms.HerbrandInstances

set_option warningAsError true
assert_not_imported OpenTuring.SetTheory.Cantorian.Basic
  OpenTuring.Theory.NF.CantorianSets OpenTuring.Theory.NFU.Syntax
  OpenTuring.Theory.ZF.Axioms OpenTuring.RegisterMachine.Basic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Theory.NF.FiniteAxioms OpenTuring.FirstOrder.FiniteTheoryCoding
open OpenTuring.FirstOrder.InternalHerbrand OpenTuring.FirstOrder.InternalProof

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    PrefixSequent language (negativeContext coreSentences : V) ∧
    PrefixSequent language (negativeContext Syntax.sentences : V) :=
  ⟨coreContext_prefix, context_prefix⟩

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (clause : Clause) {q : V}
    (h : OpenTuring.FirstOrder.InternalHerbrand.Instance language (neg language (⌜Syntax.sentence clause⌝ : V)) q) :
    ∃ arguments : Fin 4 → Bootstrapping.Term V language,
      q = ((⌜∼Syntax.body clause⌝ : Bootstrapping.Semiformula V language 4).subst arguments).val :=
  instance_arguments clause h

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (proof : Provable coreTheory (^⊥ : V)) :
    ∃ result : V, Expansion language (negativeContext coreSentences) result ∧
      DerivableBelow (∅ : Theory language) 0 result :=
  core_herbrand_of_refutation proof

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (proof : Provable theory (^⊥ : V)) :
    ∃ result : V, Expansion language (negativeContext Syntax.sentences) result ∧
      DerivableBelow (∅ : Theory language) 0 result :=
  herbrand_of_refutation proof

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.FirstOrder.FiniteTheoryCoding.negativeContext_formed,
  `OpenTuring.FirstOrder.FiniteTheoryCoding.negativeContext_closed,
  `OpenTuring.FirstOrder.FiniteTheoryCoding.negativeContext_covers,
  `OpenTuring.Theory.NF.FiniteAxioms.core_herbrand_of_refutation,
  `OpenTuring.Theory.NF.FiniteAxioms.herbrand_of_refutation,
  `OpenTuring.FirstOrder.InternalHerbrand.Instance.typed_existential,
  `OpenTuring.Theory.NF.FiniteAxioms.instance_arguments,
  `OpenTuring.Theory.NF.FiniteAxioms.core_herbrand_instances_of_refutation,
  `OpenTuring.Theory.NF.FiniteAxioms.herbrand_instances_of_refutation]
