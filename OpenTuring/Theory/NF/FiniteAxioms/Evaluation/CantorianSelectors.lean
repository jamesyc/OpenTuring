module
public import OpenTuring.SetTheory.Supported.SelectorContext
public import OpenTuring.SetTheory.Supported.TypedSelectionGuards
public import OpenTuring.SetTheory.Supported.TypedBijectionConditions
public import OpenTuring.SetTheory.Supported.TypedFlags
public import OpenTuring.SetTheory.Supported.CanonicalMixedGraphDefinitions
public import OpenTuring.SetTheory.Graphs.BoundedRelationWitnesses
import Mathlib.Tactic.FinCases

/-! The optional ten Cantorian operations on a nine-slot local
neighborhood. Full canonical mixed graphs, bounded relation flags, and
coherent failure witnesses are supplied by independent set-theoretic
library components. The pure NF selector family does not import this file.
The exported finite index corresponds to operation symbols 22 through 31.
-/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianSelectors
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower
open TypedRelations TypedOperations
namespace Context

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def flagLevels (i : Fin 4) : V → V := SelectorContext.level (i.val + 1)
noncomputable def failureLevels (i : Fin 4) : V → V := SelectorContext.level (i.val + 5)
noncomputable def mixedLevels (i : Fin 5) : V → V := SelectorContext.level (i.val + 1)

theorem flagLevels_defined (i : Fin 4) : ℒₛₑₜ-function₁[V] (flagLevels (V := V) i) := SelectorContext.level_defined _
theorem failureLevels_defined (i : Fin 4) : ℒₛₑₜ-function₁[V] (failureLevels (V := V) i) := SelectorContext.level_defined _
theorem mixedLevels_defined (i : Fin 5) : ℒₛₑₜ-function₁[V] (mixedLevels (V := V) i) := SelectorContext.level_defined _

noncomputable def domain (context : V) : V := value (types ladder top) (SelectorContext.level 5 context)
noncomputable def fallback (context : V) : V := order.leastMember (domain ladder top context)

theorem domain_defined : ℒₛₑₜ-function₁[V] (domain ladder top) :=
  Language.DefinableFunction₂.comp (Language.DefinableFunction.const _) (SelectorContext.level_defined 5)
theorem fallback_defined : ℒₛₑₜ-function₁[V] (fallback ladder top) :=
  Language.DefinableFunction₁.comp (F := order.leastMember) (hF := order.leastMember_defined) (domain_defined ladder top)

noncomputable def source (context : V) : V :=
  objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
    (SelectorContext.first context) (SelectorContext.level 2 context)

noncomputable def target (context : V) : V :=
  singletonPreimage ladder top (SelectorContext.level 1 context) (SelectorContext.level 2 context)
    (SelectorContext.second context)

theorem source_defined : ℒₛₑₜ-function₁[V] (source ladder top) :=
  Language.DefinableFunction₂.comp
    (hF := objectExtension_uniform_defined (pool ladder top) (books ladder top) (decoders ladder top))
    SelectorContext.first_defined (SelectorContext.level_defined 2)
theorem target_defined : ℒₛₑₜ-function₁[V] (target ladder top) :=
  Language.DefinableFunction₃.comp (hF := singletonPreimage_defined ladder top)
    (SelectorContext.level_defined 1) (SelectorContext.level_defined 2) SelectorContext.second_defined

noncomputable def mixed (context : V) : V :=
  mixedObject ladder top (fun i => mixedLevels i context) (source ladder top context) (target ladder top context)

theorem mixed_defined : ℒₛₑₜ-function₁[V] (mixed ladder top) :=
  mixedObject_context_defined ladder top mixedLevels (source ladder top) (target ladder top)
    mixedLevels_defined (source_defined ladder top) (target_defined ladder top)

def condition (flag : Fin 3) : V → Prop :=
  TypedBijections.Flag ladder top flagLevels SelectorContext.first SelectorContext.second flag

theorem condition_defined (flag : Fin 3) : ℒₛₑₜ-predicate[V] (condition ladder top flag) :=
  TypedBijections.flag_defined ladder top flagLevels SelectorContext.first SelectorContext.second
    flagLevels_defined SelectorContext.first_defined SelectorContext.second_defined flag

noncomputable def flag (index : Fin 3) (context : V) : V :=
  flagObject ladder top (SelectorContext.level 4 context) (SelectorContext.level 5 context)
    (condition ladder top index context)

theorem flag_defined (index : Fin 3) : ℒₛₑₜ-function₁[V] (flag ladder top index) :=
  flagObject_context_defined ladder top (SelectorContext.level 4) (SelectorContext.level 5)
    (condition ladder top index) (SelectorContext.level_defined 4) (SelectorContext.level_defined 5)
    (condition_defined ladder top index)

noncomputable def failureSource : V → V :=
  TypedBijections.members ladder top failureLevels SelectorContext.second true
noncomputable def failureTarget : V → V :=
  TypedBijections.members ladder top failureLevels SelectorContext.second false
def failureRelation : V → V → V → Prop := TypedBijections.Edge ladder top failureLevels SelectorContext.first

theorem failureSource_defined : ℒₛₑₜ-function₁[V] (failureSource ladder top) :=
  TypedBijections.members_defined ladder top failureLevels SelectorContext.second
    failureLevels_defined SelectorContext.second_defined true
theorem failureTarget_defined : ℒₛₑₜ-function₁[V] (failureTarget ladder top) :=
  TypedBijections.members_defined ladder top failureLevels SelectorContext.second
    failureLevels_defined SelectorContext.second_defined false
theorem failureRelation_defined : ℒₛₑₜ-relation₃[V] (failureRelation ladder top) :=
  TypedBijections.edge_defined ladder top failureLevels SelectorContext.first
    failureLevels_defined SelectorContext.first_defined
theorem reverseFailureRelation_defined :
    ℒₛₑₜ-relation₃[V] (fun context first second => failureRelation ladder top context second first) :=
  Language.DefinableRel₃.comp (hP := failureRelation_defined ladder top)
    (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 2)
    (Language.DefinableFunction.projection 1)

noncomputable def missingSource : V → V :=
  RelationBijection.totalityWitness order (domain ladder top) (failureSource ladder top) (failureTarget ladder top)
    (failureRelation ladder top) (domain_defined ladder top) (failureSource_defined ladder top)
    (failureTarget_defined ladder top) (failureRelation_defined ladder top)

noncomputable def missingTarget : V → V :=
  RelationBijection.totalityWitness order (domain ladder top) (failureTarget ladder top) (failureSource ladder top)
    (fun context first second => failureRelation ladder top context second first) (domain_defined ladder top)
    (failureTarget_defined ladder top) (failureSource_defined ladder top) (reverseFailureRelation_defined ladder top)

theorem missingSource_defined : ℒₛₑₜ-function₁[V] (missingSource ladder top) :=
  RelationBijection.totalityWitness_defined order (domain_defined ladder top) (failureSource_defined ladder top)
    (failureTarget_defined ladder top) (failureRelation_defined ladder top)
theorem missingTarget_defined : ℒₛₑₜ-function₁[V] (missingTarget ladder top) :=
  RelationBijection.totalityWitness_defined order (domain_defined ladder top) (failureTarget_defined ladder top)
    (failureSource_defined ladder top) (reverseFailureRelation_defined ladder top)

noncomputable def failure (slot : Fin 4) : V → V :=
  RelationBijection.failureComponent order (failureSource ladder top) (failureTarget ladder top) (fallback ladder top)
    (failureRelation ladder top) (failureSource_defined ladder top) (failureTarget_defined ladder top)
    (failureRelation_defined ladder top) slot

theorem failure_defined (slot : Fin 4) : ℒₛₑₜ-function₁[V] (failure ladder top slot) :=
  RelationBijection.failureComponent_defined order (failureSource_defined ladder top) (failureTarget_defined ladder top)
    (failureRelation_defined ladder top) (fallback_defined ladder top) slot

noncomputable def raw (tag : Fin 10) : V → V :=
  ![mixed ladder top,flag ladder top 0,flag ladder top 1,flag ladder top 2,
    missingSource ladder top,missingTarget ladder top,
    failure ladder top 0,failure ladder top 1,failure ladder top 2,failure ladder top 3] tag

theorem raw_defined (tag : Fin 10) : ℒₛₑₜ-function₁[V] (raw ladder top tag) := by
  fin_cases tag
  · exact mixed_defined ladder top
  · exact flag_defined ladder top 0
  · exact flag_defined ladder top 1
  · exact flag_defined ladder top 2
  · exact missingSource_defined ladder top
  · exact missingTarget_defined ladder top
  · exact failure_defined ladder top 0
  · exact failure_defined ladder top 1
  · exact failure_defined ladder top 2
  · exact failure_defined ladder top 3

end Context

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def guarded (tag : Fin 10) (context : V) : V :=
  boundedFallback order (Context.domain ladder top context) (Context.raw ladder top tag context)

noncomputable def select (tag : Fin 10) (neighborhood first second : V) : V :=
  guarded ladder top tag (SelectorContext.pack neighborhood first second)

theorem select_defined (tag : Fin 10) : ℒₛₑₜ-function₃[V] (select ladder top tag) :=
  Language.DefinableFunction₂.comp (hF := boundedFallback_defined order)
    (Language.DefinableFunction₁.comp (hF := Context.domain_defined ladder top) SelectorContext.pack_defined)
    (Language.DefinableFunction₁.comp (hF := Context.raw_defined ladder top tag) SelectorContext.pack_defined)

theorem select_mem (tag : Fin 10) {neighborhood : V}
    (inside : value neighborhood ((5 : Nat) : V) ∈ succ (top : V)) (proper : value neighborhood ((5 : Nat) : V) ≠ 0)
    (first second : V) :
    select ladder top tag neighborhood first second ∈ value (types ladder top) (value neighborhood ((5 : Nat) : V)) := by
  have nonempty : ∃ object, object ∈ Context.domain ladder top (SelectorContext.pack neighborhood first second) := by
    simpa only [Context.domain,SelectorContext.level_pack] using
      (show ∃ object, object ∈ value (types ladder top) (value neighborhood ((5 : Nat) : V)) from
        ⟨emptyPreobject,empty_mem ladder top inside proper⟩)
  simpa only [select,guarded,Context.domain,SelectorContext.level_pack] using
    boundedFallback_mem order nonempty (Context.raw ladder top tag (SelectorContext.pack neighborhood first second))

theorem select_of_raw_mem (tag : Fin 10) {neighborhood first second : V}
    (inside : Context.raw ladder top tag (SelectorContext.pack neighborhood first second) ∈
      Context.domain ladder top (SelectorContext.pack neighborhood first second)) :
    select ladder top tag neighborhood first second = Context.raw ladder top tag (SelectorContext.pack neighborhood first second) :=
  boundedFallback_of_mem order inside

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianSelectors
