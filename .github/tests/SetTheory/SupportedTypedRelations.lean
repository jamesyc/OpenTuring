module
import OTAxiomCheck
import OpenTuring.SetTheory.Supported.TypedRelationsLaws
import OpenTuring.SetTheory.Supported.TypedRelationsColumnWitness
import OpenTuring.SetTheory.Supported.TypedPairProjections
import OpenTuring.SetTheory.Supported.TypedRelationsDefaults
import OpenTuring.SetTheory.Supported.SelectorEntries

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.SetTheory.Cantorian.Basic OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .unionEq OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Supported.SelectorEntries.setEntry,
  `OpenTuring.SetTheory.Supported.SelectorEntries.witnessEntry,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.ordered_injective,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.ordered_action_entry,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.orderedFormula_iff,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.formulaObject_spec,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.formulaObject_uniform_defined,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.ordered_uniform_defined,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.singletonClass_spec,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.singletonImage_spec,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.verticalCylinder_pair,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.converse_pair,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.universalColumn_spec,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.subsetRelation_pair,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.singletonLift_pair,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.tripleProjection_triple,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.singletonImage_singleton,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.formulaWitness_uniform_defined,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.formulaWitness_fallback,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.differenceWitness_spec,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.relativeDifferenceWitness_spec,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.singletonPreimage_of_singleton,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.universalFailure_spec,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.pairProjection_first,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.pairProjection_second,
  `OpenTuring.SetTheory.Supported.boundedFallback_mem,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.typeGuard_mem]

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower
open OpenTuring.SetTheory.Supported.Tower.TypedRelations

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- An actual relation object reverses every designated typed pair. -/
example {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
    {levels : Fin 4 → V} (slice : ProperSlice top levels) {argument : V}
    (argumentIn : argument ∈ value (types ladder top) (levels 3)) :
    ∃ relation ∈ value (types ladder top) (levels 3),
      ∀ first ∈ value (types ladder top) (levels 0), ∀ second ∈ value (types ladder top) (levels 0),
        orderedObject ladder top (levels 0) (levels 1) (levels 2) first second ∈
            objectExtension (pool ladder top) (books ladder top) (decoders ladder top) relation (levels 2) ↔
          orderedObject ladder top (levels 0) (levels 1) (levels 2) second first ∈
            objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 2) := by
  exact ⟨converseObject ladder top levels argument,converse_mem ladder top slice argument,
    fun _ firstIn _ secondIn => converse_pair ladder top slice argumentIn firstIn secondIn⟩

/-- Distinct upper objects have a constructed lower witness, with no
separate witness-existence premise. -/
example {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
    {levels : Fin 2 → V} (slice : ProperSlice top levels) {first second : V}
    (firstIn : first ∈ value (types ladder top) (levels 1))
    (secondIn : second ∈ value (types ladder top) (levels 1)) (different : first ≠ second) :
    ∃ witness ∈ value (types ladder top) (levels 0),
      ¬(witness ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) first (levels 0) ↔
        witness ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) second (levels 0)) :=
  ⟨differenceWitness ladder top levels first second,differenceWitness_mem ladder top slice first second,
    differenceWitness_spec ladder top slice firstIn secondIn different⟩

/-- Independent clients can choose their own slot layout, without any
finite-theory selector table or its displacement conventions. -/
noncomputable example {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order)
    (top : Ordinal V) (slots : Fin 2 → Nat) : {f : V → V // ℒₛₑₜ-function₁[V] f} :=
  SelectorEntries.witnessEntry ladder top slots 0 differenceWitnessFormula
    ![SelectorContext.first,SelectorContext.second] SelectorEntries.both_defined
