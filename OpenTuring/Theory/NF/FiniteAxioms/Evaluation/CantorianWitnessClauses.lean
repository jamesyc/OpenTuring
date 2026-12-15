module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianSelectorLaws
public import OpenTuring.SetTheory.Supported.TypedBijectionCongruence

/-! Readback of the twelve relation-failure clauses. A flag and a witness
are evaluated at different centres; literal equality of their four-stage
relation data is the only connection needed. All witness conclusions are
derived from the concrete bounded selections. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianWitnessClauses
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower OpenTuring.SetTheory.Supported.Tower.TypedRelations
open CantorianSelectors

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem condition_denied {flagContext witnessContext : V}
    (stages : ∀ i, Context.flagLevels i flagContext = Context.failureLevels i witnessContext)
    (graphs : SelectorContext.first flagContext = SelectorContext.first witnessContext)
    (frames : SelectorContext.second flagContext = SelectorContext.second witnessContext)
    (framed : TypedBijections.Framed ladder top Context.failureLevels SelectorContext.second witnessContext)
    (index : Fin 3) (denied : ¬Context.condition ladder top index flagContext) :
    ¬TypedBijections.Condition ladder top Context.failureLevels SelectorContext.first SelectorContext.second index witnessContext := by
  intro holds
  apply denied
  exact (TypedBijections.flag_congr ladder top stages frames graphs index).mpr ⟨framed,holds⟩

theorem source_missing {context : V}
    (slice : ProperSlice top (fun i => Context.failureLevels i context))
    (denied : ¬TypedBijections.Condition ladder top Context.failureLevels SelectorContext.first SelectorContext.second 0 context) :
    guarded ladder top 4 context ∈ Context.failureSource ladder top context ∧
      ∀ point ∈ Context.failureTarget ladder top context,
        ¬Context.failureRelation ladder top context (guarded ladder top 4 context) point := by
  have missing := missingSource_spec ladder top slice denied
  exact ⟨missing.1,fun point member edge => missing.2 ⟨point,member,edge⟩⟩

theorem target_missing {context : V}
    (slice : ProperSlice top (fun i => Context.failureLevels i context))
    (denied : ¬TypedBijections.Condition ladder top Context.failureLevels SelectorContext.first SelectorContext.second 1 context) :
    guarded ladder top 5 context ∈ Context.failureTarget ladder top context ∧
      ∀ point ∈ Context.failureSource ladder top context,
        ¬Context.failureRelation ladder top context point (guarded ladder top 5 context) := by
  have missing := missingTarget_spec ladder top slice denied
  exact ⟨missing.1,fun point member edge => missing.2 ⟨point,member,edge⟩⟩

theorem coherent_failure {context : V}
    (slice : ProperSlice top (fun i => Context.failureLevels i context))
    (denied : ¬TypedBijections.Condition ladder top Context.failureLevels SelectorContext.first SelectorContext.second 2 context) :
    guarded ladder top 6 context ∈ Context.failureSource ladder top context ∧
    guarded ladder top 7 context ∈ Context.failureTarget ladder top context ∧
    guarded ladder top 8 context ∈ Context.failureSource ladder top context ∧
    guarded ladder top 9 context ∈ Context.failureTarget ladder top context ∧
    Context.failureRelation ladder top context (guarded ladder top 6 context) (guarded ladder top 7 context) ∧
    Context.failureRelation ladder top context (guarded ladder top 8 context) (guarded ladder top 9 context) ∧
    ¬(guarded ladder top 6 context = guarded ladder top 8 context ↔
      guarded ladder top 7 context = guarded ladder top 9 context) := by
  obtain ⟨tuple,failure,components⟩ := coherent_failure_spec ladder top slice denied
  have first := components 0
  have second := components 1
  have third := components 2
  have fourth := components 3
  change guarded ladder top 6 context = RelationBijection.firstSource tuple at first
  change guarded ladder top 7 context = RelationBijection.firstTarget tuple at second
  change guarded ladder top 8 context = RelationBijection.secondSource tuple at third
  change guarded ladder top 9 context = RelationBijection.secondTarget tuple at fourth
  rw [first,second,third,fourth]
  exact failure

theorem failure_equal_targets {context : V}
    (slice : ProperSlice top (fun i => Context.failureLevels i context))
    (denied : ¬TypedBijections.Condition ladder top Context.failureLevels SelectorContext.first SelectorContext.second 2 context)
    (different : guarded ladder top 6 context ≠ guarded ladder top 8 context) :
    guarded ladder top 7 context = guarded ladder top 9 context := by
  have failure := coherent_failure ladder top slice denied
  have mismatch := failure.2.2.2.2.2.2
  tauto

theorem failure_different_targets {context : V}
    (slice : ProperSlice top (fun i => Context.failureLevels i context))
    (denied : ¬TypedBijections.Condition ladder top Context.failureLevels SelectorContext.first SelectorContext.second 2 context)
    (same : guarded ladder top 6 context = guarded ladder top 8 context) :
    guarded ladder top 7 context ≠ guarded ladder top 9 context := by
  have failure := coherent_failure ladder top slice denied
  have mismatch := failure.2.2.2.2.2.2
  tauto

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianWitnessClauses
