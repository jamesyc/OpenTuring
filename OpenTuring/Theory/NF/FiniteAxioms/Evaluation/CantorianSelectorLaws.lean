module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianSelectors
import Mathlib.Tactic.FinCases

/-! Exact readback of the optional Cantorian selectors on proper local
slices. Coherent counterexample components come from one selected tuple.
Mixed-graph readback uses actual pointwise supports for the complete two
member sets. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianSelectors
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Actions
open OpenTuring.SetTheory.Supported.Tower
open TypedRelations TypedOperations

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

def flagIndex (index : Fin 3) : Fin 10 := ⟨index.val+1,by omega⟩
def failureIndex (index : Fin 4) : Fin 10 := ⟨index.val+6,by omega⟩

theorem raw_flag (index : Fin 3) : Context.raw ladder top (flagIndex index) = Context.flag ladder top index := by
  fin_cases index <;> rfl
theorem raw_failure (index : Fin 4) : Context.raw ladder top (failureIndex index) = Context.failure ladder top index := by
  fin_cases index <;> rfl

theorem domain_nonempty {context : V}
    (bounded : SelectorContext.level 5 context ∈ succ (top : V)) (proper : SelectorContext.level 5 context ≠ 0) :
    ∃ object, object ∈ Context.domain ladder top context := ⟨emptyPreobject,empty_mem ladder top bounded proper⟩

theorem guarded_eq_raw (tag : Fin 10) {context : V}
    (inside : Context.raw ladder top tag context ∈ Context.domain ladder top context) :
    guarded ladder top tag context = Context.raw ladder top tag context := boundedFallback_of_mem order inside

theorem flag_mem (index : Fin 3) {context : V}
    (bounded : SelectorContext.level 5 context ∈ succ (top : V)) (proper : SelectorContext.level 5 context ≠ 0) :
    Context.flag ladder top index context ∈ Context.domain ladder top context := flagObject_mem ladder top bounded proper _

theorem guarded_flag (index : Fin 3) {context : V}
    (bounded : SelectorContext.level 5 context ∈ succ (top : V)) (proper : SelectorContext.level 5 context ≠ 0) :
    guarded ladder top (flagIndex index) context = Context.flag ladder top index context := by
  rw [guarded,raw_flag]
  exact boundedFallback_of_mem order (flag_mem ladder top index bounded proper)

theorem guarded_flag_reads (index : Fin 3) {context point : V}
    (bounded : SelectorContext.level 5 context ∈ succ (top : V)) (proper : SelectorContext.level 5 context ≠ 0)
    (lowerProper : SelectorContext.level 4 context ≠ 0)
    (below : SelectorContext.level 4 context ∈ SelectorContext.level 5 context)
    (pointIn : point ∈ value (types ladder top) (SelectorContext.level 4 context)) :
    point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (guarded ladder top (flagIndex index) context) (SelectorContext.level 4 context) ↔
        Context.condition ladder top index context := by
  rw [guarded_flag ladder top index bounded proper]
  exact flagObject_reads ladder top bounded proper lowerProper below pointIn _

theorem missingSource_mem {context : V}
    (bounded : SelectorContext.level 5 context ∈ succ (top : V)) (proper : SelectorContext.level 5 context ≠ 0) :
    Context.missingSource ladder top context ∈ Context.domain ladder top context :=
  RelationBijection.totalityWitness_mem order (Context.domain_defined ladder top) (Context.failureSource_defined ladder top)
    (Context.failureTarget_defined ladder top) (Context.failureRelation_defined ladder top)
    (domain_nonempty ladder top bounded proper)

theorem missingTarget_mem {context : V}
    (bounded : SelectorContext.level 5 context ∈ succ (top : V)) (proper : SelectorContext.level 5 context ≠ 0) :
    Context.missingTarget ladder top context ∈ Context.domain ladder top context :=
  RelationBijection.totalityWitness_mem order (Context.domain_defined ladder top) (Context.failureTarget_defined ladder top)
    (Context.failureSource_defined ladder top) (Context.reverseFailureRelation_defined ladder top)
    (domain_nonempty ladder top bounded proper)

theorem failure_mem {context : V}
    (slice : ProperSlice top (fun i => Context.failureLevels i context)) (slot : Fin 4) :
    Context.failure ladder top slot context ∈ Context.domain ladder top context :=
  RelationBijection.failureComponent_mem order (Context.failureSource_defined ladder top) (Context.failureTarget_defined ladder top)
    (Context.failureRelation_defined ladder top)
    (TypedBijections.members_typed ladder top Context.failureLevels SelectorContext.second slice true)
    (TypedBijections.members_typed ladder top Context.failureLevels SelectorContext.second slice false)
    (order.leastMember_mem (domain_nonempty ladder top (slice.bounded 0) (slice.proper 0))) slot

theorem guarded_failure {context : V}
    (slice : ProperSlice top (fun i => Context.failureLevels i context)) (slot : Fin 4) :
    guarded ladder top (failureIndex slot) context = Context.failure ladder top slot context := by
  rw [guarded,raw_failure]
  exact boundedFallback_of_mem order (failure_mem ladder top slice slot)

theorem missingSource_spec {context : V}
    (slice : ProperSlice top (fun i => Context.failureLevels i context))
    (fails : ¬RelationBijection.Total (Context.failureSource ladder top context)
      (Context.failureTarget ladder top context) (Context.failureRelation ladder top context)) :
    RelationBijection.Missing (Context.failureSource ladder top) (Context.failureTarget ladder top)
      (Context.failureRelation ladder top) context (guarded ladder top 4 context) := by
  have same := guarded_eq_raw ladder top (4 : Fin 10)
    (missingSource_mem ladder top (slice.bounded 0) (slice.proper 0))
  rw [same]
  exact RelationBijection.totalityWitness_spec order (Context.domain_defined ladder top) (Context.failureSource_defined ladder top)
    (Context.failureTarget_defined ladder top) (Context.failureRelation_defined ladder top)
    (TypedBijections.members_typed ladder top Context.failureLevels SelectorContext.second slice true) fails

theorem missingTarget_spec {context : V}
    (slice : ProperSlice top (fun i => Context.failureLevels i context))
    (fails : ¬RelationBijection.Onto (Context.failureSource ladder top context)
      (Context.failureTarget ladder top context) (Context.failureRelation ladder top context)) :
    RelationBijection.Missing (Context.failureTarget ladder top) (Context.failureSource ladder top)
      (fun context first second => Context.failureRelation ladder top context second first) context (guarded ladder top 5 context) := by
  have same := guarded_eq_raw ladder top (5 : Fin 10)
    (missingTarget_mem ladder top (slice.bounded 0) (slice.proper 0))
  rw [same]
  exact RelationBijection.totalityWitness_spec order (Context.domain_defined ladder top) (Context.failureTarget_defined ladder top)
    (Context.failureSource_defined ladder top) (Context.reverseFailureRelation_defined ladder top)
    (TypedBijections.members_typed ladder top Context.failureLevels SelectorContext.second slice false) fails

theorem coherent_failure_spec {context : V}
    (slice : ProperSlice top (fun i => Context.failureLevels i context))
    (fails : ¬RelationBijection.ReflectsEquality (Context.failureSource ladder top context)
      (Context.failureTarget ladder top context) (Context.failureRelation ladder top context)) :
    ∃ tuple, RelationBijection.Failure (Context.failureSource ladder top) (Context.failureTarget ladder top)
      (Context.failureRelation ladder top) context tuple ∧
      ∀ slot, guarded ladder top (failureIndex slot) context = RelationBijection.component slot tuple := by
  obtain ⟨tuple,failure,components⟩ := RelationBijection.failureComponent_spec order
    (fallback := Context.fallback ladder top) (Context.failureSource_defined ladder top) (Context.failureTarget_defined ladder top)
    (Context.failureRelation_defined ladder top) fails
  exact ⟨tuple,failure,fun slot => (guarded_failure ladder top slice slot).trans (components slot)⟩

theorem mixed_extension {context support : V}
    (slice : ProperSlice top (fun i => Context.mixedLevels i context))
    (sameDomain : CanonicalEnumeration.domain order (Context.source ladder top context) =
      CanonicalEnumeration.domain order (Context.target ladder top context))
    (finite : InternallyFinite support)
    (typed : support ⊆ tokens (pool ladder top) (Context.mixedLevels 4 context))
    (fixedSource : ∀ moving ∈ automorphisms (pool ladder top) (books ladder top) (Context.mixedLevels 4 context),
      Fixes moving support → Fixes (chainObjectMaps ladder top (fun i => Context.mixedLevels i context) moving 1)
        (Context.source ladder top context))
    (fixedTarget : ∀ moving ∈ automorphisms (pool ladder top) (books ladder top) (Context.mixedLevels 4 context),
      Fixes moving support → Fixes (chainObjectMaps ladder top (fun i => Context.mixedLevels i context) moving 0)
        (Context.target ladder top context)) :
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top) (guarded ladder top 0 context)
      (Context.mixedLevels 3 context) =
        mixedImage ladder top (fun i => Context.mixedLevels i context) (Context.source ladder top context)
          (Context.target ladder top context) := by
  have same := guarded_eq_raw ladder top (0 : Fin 10)
    (mixedObject_mem ladder top slice (Context.source ladder top context) (Context.target ladder top context))
  rw [same]
  exact mixedObject_extension ladder top slice sameDomain (singletonPreimage_typed ladder top _ _ _) finite typed fixedSource fixedTarget

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianSelectors
