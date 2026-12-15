module
import OTAxiomCheck
import OpenTuring.Theory.NF.FiniteAxioms.HerbrandBounds
import OpenTuring.Theory.NF.FiniteAxioms.LocalInstances
import OpenTuring.Theory.NF.FiniteAxioms.LocalBounds

set_option warningAsError true
assert_not_imported OpenTuring.SetTheory.Cantorian.Basic
  OpenTuring.Theory.NF.CantorianSets OpenTuring.Theory.NFU.Syntax
  OpenTuring.Theory.ZF.Axioms OpenTuring.RegisterMachine.Basic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Theory.NF.FiniteAxioms OpenTuring.FirstOrder.InternalProof

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (proof : Provable coreTheory (^⊥ : V)) :
    ∃ source bound : V, DerivableBelow (∅ : Theory language) 0 source ∧
      ∀ q ∈ source, ∃ clause ∈ coreClauses.map Sum.inl, ∃ arguments : V,
        IsTermVec language 4 arguments ∧ q = HerbrandBounds.instanceCode clause arguments ∧
          ∀ term ∈ Numerical.support clause,
            OpenTuring.ArithmeticModel.TermDefinability.value term
              (LocalTerms.terms 4 0 arguments) < bound :=
  HerbrandBounds.bounded_core_herbrand_of_refutation proof

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {Target : Language} [Target.Encodable] [Target.LORDefinable]
    (read : V → V) (graph : 𝚺ᴬ₁.Semisentence 2)
    (defined : 𝚺ᴬ₁-Function₁ read via graph)
    (formed : ∀ n, IsFormula Target (read n))
    (proof : Provable theory (^⊥ : V)) :
    ∃ result : V, DerivableBelow (∅ : Theory Target) 0 result ∧
      ∀ p ∈ result, ∃ clause ∈ clauses,
        ∃ arguments : Fin 4 → Bootstrapping.Term V language,
          p = neg Target (LocalReading.matrix (Target := Target) read (Syntax.body clause)
            (fun i => LocalTerms.term 0 (arguments i).val)) :=
  LocalReading.read_refutation read graph defined formed proof

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.ArithmeticModel.TermDefinability.value_definable,
  `OpenTuring.ArithmeticModel.TermDefinability.value_matrix,
  `OpenTuring.FirstOrder.InternalTermEvaluation.typed_vector,
  `OpenTuring.Theory.NF.FiniteAxioms.LocalReading.assignment_shift,
  `OpenTuring.Theory.NF.FiniteAxioms.LocalReading.formula_substitution,
  `OpenTuring.Theory.NF.FiniteAxioms.LocalReading.read_core_refutation,
  `OpenTuring.Theory.NF.FiniteAxioms.LocalReading.read_refutation,
  `OpenTuring.Theory.NF.FiniteAxioms.LocalReading.read_bounded_refutation,
  `OpenTuring.Theory.NF.FiniteAxioms.HerbrandBounds.boundedInstance_definable,
  `OpenTuring.Theory.NF.FiniteAxioms.HerbrandBounds.bound_instances,
  `OpenTuring.Theory.NF.FiniteAxioms.HerbrandBounds.bounded_core_herbrand_of_refutation,
  `OpenTuring.Theory.NF.FiniteAxioms.HerbrandBounds.bounded_herbrand_of_refutation]
