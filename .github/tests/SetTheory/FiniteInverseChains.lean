module
import OTAxiomCheck
import OpenTuring.SetTheory.Recursion.FiniteInverseChains

set_option warningAsError true
assert_not_imported OpenTuring.SetTheory.Supported.InverseRelation
  OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Semantics
  OpenTuring.Machine.PartialRun

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Recursion.FiniteInverseChains

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

example (order : DefinableGlobalWellOrder V) {relation witness : V → V → Prop}
    (relationDefined : ℒₛₑₜ-relation[V] relation)
    (witnessDefined : ℒₛₑₜ-relation[V] witness)
    (functional : Functional relation)
    (hasWitness : ∀ state, (∃ next, relation state next) → ∃ label, witness state label)
    (descends : ∀ state next label, relation state next → witness state label →
      (∃ after, relation next after) → ∃ earlier, witness next earlier ∧ order.relation earlier label)
    (state : V) : ∃ count, HasDepth relation state count ∧
      ∀ other, HasDepth relation state other → other = count := by
  obtain ⟨count,chain⟩ := terminates order relationDefined witnessDefined hasWitness descends state
  exact ⟨count,chain,fun _ other => other.unique relationDefined functional chain⟩

example {relation : V → V → Prop} (defined : ℒₛₑₜ-relation[V] relation)
    (functional : Functional relation) {state next : V} (edge : relation state next)
    (terminating : ∃ count, HasDepth relation next count) :
    Even relation state ↔ ¬Even relation next :=
  parity_flip defined functional edge terminating

example {count : V} (finite : count ∈ (ω : V)) :
    OpenTuring.OmegaInterpretation.parity count = 0 ↔
      ∃ half ∈ (ω : V), count = OpenTuring.OmegaInterpretation.add half half :=
  OpenTuring.OmegaInterpretation.parity_zero_iff_double finite

example {relation : V → V → Prop} {domain : V → Prop}
    (relationDefined : ℒₛₑₜ-relation[V] relation) (functional : Functional relation)
    (closed : ∀ state next, relation state next → domain next)
    (map : V → V) (mapDefined : ℒₛₑₜ-function₁[V] map)
    (preserves : ∀ state next, domain state → domain next → relation state next →
      relation (map state) (map next))
    (terminal : ∀ state, domain state → (∀ next, ¬relation state next) →
      ∀ next, ¬relation (map state) next)
    {state : V} (typed : domain state) (terminating : ∃ count, HasDepth relation state count) :
    Even relation (map state) ↔ Even relation state :=
  even_map_iff relationDefined functional closed map mapDefined preserves terminal typed terminating

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Recursion.FiniteInverseChains.chain_defined,
  `OpenTuring.SetTheory.Recursion.FiniteInverseChains.terminates,
  `OpenTuring.SetTheory.Recursion.FiniteInverseChains.HasDepth.unique,
  `OpenTuring.SetTheory.Recursion.FiniteInverseChains.depth_defined,
  `OpenTuring.SetTheory.Recursion.FiniteInverseChains.depth_succ,
  `OpenTuring.SetTheory.Recursion.FiniteInverseChains.parity_flip,
  `OpenTuring.SetTheory.Recursion.FiniteInverseChains.HasDepth.map,
  `OpenTuring.SetTheory.Recursion.FiniteInverseChains.depth_map,
  `OpenTuring.SetTheory.Recursion.FiniteInverseChains.even_map_iff,
  `OpenTuring.OmegaInterpretation.parity_defines,
  `OpenTuring.OmegaInterpretation.parity_zero_iff_double,
  `OpenTuring.OmegaInterpretation.parity_one_iff_successor_double]
