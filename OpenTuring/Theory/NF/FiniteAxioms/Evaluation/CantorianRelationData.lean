module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CoreEvaluation
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianFlagAtoms
public import OpenTuring.SetTheory.Supported.TypedSingletonImages
public import OpenTuring.SetTheory.Supported.TypedSliceRestriction
public import OpenTuring.SetTheory.Graphs.RelationReindexing
public import OpenTuring.SetTheory.Supported.RestrictedRelationGraphSupports
import Mathlib.Tactic.FinCases

/-! The actual source, singleton-image target, and restricted relation
seen by the optional flags and failure witnesses in one placement window. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower OpenTuring.SetTheory.Recursion
open OpenTuring.SetTheory.Supported.Tower.TypedRelations
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open OpenTuring.Encoding.Pairing.Square
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {ladder : ClosedLadder order} {top : Ordinal V}
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {placement : V} {base : arithmeticTranslation.Model V}

noncomputable def imageCode (object : N) : N := Numerical.binaryValue 18 object 0
noncomputable def frameCode (object : N) : N :=
  Numerical.binaryValue 1 (Numerical.binaryValue 0 object 0) (Numerical.binaryValue 1 object (imageCode object))

noncomputable def failureContext (ladder : ClosedLadder order) (top : Ordinal V)
    (placement : V) (base graph object : N) : V :=
  contextAt placement base 1 (evalAt ladder top placement base graph 4) (evalAt ladder top placement base (frameCode object) 4)

noncomputable def flagContext (ladder : ClosedLadder order) (top : Ordinal V)
    (placement : V) (base graph object : N) : V :=
  contextAt placement base 5 (evalAt ladder top placement base graph 4) (evalAt ladder top placement base (frameCode object) 4)

theorem Window.slice_from (window : Window top placement base) {length : Nat} (start : Nat)
    (available : start+length+2 ≤ 6) :
    ProperSlice top (fun i : Fin (length+2) => level placement base (start+i.val)) :=
  window.slice.shift start available

theorem Window.failure_stage (window : Window top placement base) (graph object : N) (index : Fin 4) :
    CantorianSelectors.Context.failureLevels index (failureContext ladder top placement base graph object) =
      level placement base (1+index.val) := by
  exact window.context_level 1 ⟨1+index.val,by omega⟩ ⟨index.val+5,by omega⟩
    (by change 1+(index.val+5) = (1+index.val)+5; omega) _ _

theorem Window.failure_slice (window : Window top placement base) (graph object : N) :
    ProperSlice top (fun i => CantorianSelectors.Context.failureLevels i (failureContext ladder top placement base graph object)) := by
  have stages := funext (window.failure_stage (ladder := ladder) graph object)
  rw [stages]
  exact window.slice_from 1 (by decide)

theorem Window.frame_value (window : Window top placement base) (object : N) :
    evalAt ladder top placement base (frameCode object) 4 =
      orderedObject ladder top (level placement base 2) (level placement base 3) (level placement base 4)
        (evalAt ladder top placement base object 2) (evalAt ladder top placement base (imageCode object) 2) :=
  window.eval_pair object (imageCode object) 2

theorem Window.failure_named (window : Window top placement base) (graph object : N) (left : Bool) :
    TypedBijections.namedObject ladder top CantorianSelectors.Context.failureLevels SelectorContext.second left
      (failureContext ladder top placement base graph object) =
      if left then evalAt ladder top placement base object 2 else evalAt ladder top placement base (imageCode object) 2 := by
  have firstIn : evalAt ladder top placement base object 2 ∈ value (types ladder top)
      (CantorianSelectors.Context.failureLevels 1 (failureContext ladder top placement base graph object)) := by
    rw [window.failure_stage]
    exact window.eval_typed object 2
  have secondIn : evalAt ladder top placement base (imageCode object) 2 ∈ value (types ladder top)
      (CantorianSelectors.Context.failureLevels 1 (failureContext ladder top placement base graph object)) := by
    rw [window.failure_stage]
    exact window.eval_typed (imageCode object) 2
  have shape : SelectorContext.second (failureContext ladder top placement base graph object) =
      orderedObject ladder top
        (CantorianSelectors.Context.failureLevels 1 (failureContext ladder top placement base graph object))
        (CantorianSelectors.Context.failureLevels 2 (failureContext ladder top placement base graph object))
        (CantorianSelectors.Context.failureLevels 3 (failureContext ladder top placement base graph object))
        (evalAt ladder top placement base object 2) (evalAt ladder top placement base (imageCode object) 2) := by
    rw [window.failure_stage graph object 1,window.failure_stage graph object 2,window.failure_stage graph object 3]
    simp only [failureContext,contextAt,SelectorContext.second_pack]
    exact window.frame_value object
  exact TypedBijections.namedObject_at_pair ladder top CantorianSelectors.Context.failureLevels SelectorContext.second
    (window.failure_slice graph object) firstIn secondIn shape left

theorem Window.failure_framed (window : Window top placement base) (graph object : N) :
    TypedBijections.Framed ladder top CantorianSelectors.Context.failureLevels SelectorContext.second
      (failureContext ladder top placement base graph object) := by
  unfold TypedBijections.Framed
  rw [window.failure_named graph object true,window.failure_named graph object false]
  rw [window.failure_stage graph object 1,window.failure_stage graph object 2,window.failure_stage graph object 3]
  change SelectorContext.second (failureContext ladder top placement base graph object) =
    orderedObject ladder top (level placement base 2) (level placement base 3) (level placement base 4)
      (evalAt ladder top placement base object 2) (evalAt ladder top placement base (imageCode object) 2)
  simp only [failureContext,contextAt,SelectorContext.second_pack]
  exact window.frame_value object

theorem Window.failure_source (window : Window top placement base) (graph object : N) :
    CantorianSelectors.Context.failureSource ladder top (failureContext ladder top placement base graph object) =
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
        (evalAt ladder top placement base object 2) (level placement base 1) := by
  unfold CantorianSelectors.Context.failureSource TypedBijections.members
  rw [window.failure_named graph object true,window.failure_stage]
  rfl

theorem Window.failure_target (window : Window top placement base) (graph object : N) :
    CantorianSelectors.Context.failureTarget ladder top (failureContext ladder top placement base graph object) =
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
        (evalAt ladder top placement base (imageCode object) 2) (level placement base 1) := by
  unfold CantorianSelectors.Context.failureTarget TypedBijections.members
  rw [window.failure_named graph object false,window.failure_stage]
  rfl

theorem Window.failure_relation (window : Window top placement base) (graph object : N) (first second : V) :
    CantorianSelectors.Context.failureRelation ladder top (failureContext ladder top placement base graph object) first second ↔
      orderedObject ladder top (level placement base 1) (level placement base 2) (level placement base 3) first second ∈
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
          (evalAt ladder top placement base graph 4) (level placement base 3) := by
  unfold CantorianSelectors.Context.failureRelation TypedBijections.Edge TypedBijections.pointPair
  rw [window.failure_stage graph object 0,window.failure_stage graph object 1,window.failure_stage graph object 2]
  simp only [failureContext,contextAt,SelectorContext.first_pack]
  rfl

theorem Window.target_image (window : Window top placement base) (graph object : N) (point : V) :
    point ∈ CantorianSelectors.Context.failureTarget ladder top (failureContext ladder top placement base graph object) ↔
      ∃ preimage ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
        (evalAt ladder top placement base object 1) (level placement base 0),
        point = singletonObject (level placement base 0) preimage := by
  rw [window.failure_target]
  have imageValue := window.eval_singletonImage (ladder := ladder) object 0 0
  change evalAt ladder top placement base (imageCode object) 2 = _ at imageValue
  rw [imageValue]
  exact singletonImage_extension_iff ladder top (window.slice_from 0 (by decide))
    (window.eval_typed object 1) point

theorem Window.flag_condition (window : Window top placement base) (index : Fin 3) (graph object : N) :
    CantorianSelectors.Context.condition ladder top index (flagContext ladder top placement base graph object) ↔
      TypedBijections.Condition ladder top CantorianSelectors.Context.failureLevels SelectorContext.first SelectorContext.second index
        (failureContext ladder top placement base graph object) := by
  have congruence := TypedBijections.flag_congr ladder top
    (frame := SelectorContext.second) (otherFrame := SelectorContext.second)
    (graph := SelectorContext.first) (otherGraph := SelectorContext.first)
    (window.flag_failure_stages (evalAt ladder top placement base graph 4) (evalAt ladder top placement base (frameCode object) 4))
    (by simp only [contextAt,SelectorContext.second_pack]) (by simp only [contextAt,SelectorContext.first_pack]) index
  exact congruence.trans (and_iff_right (window.failure_framed graph object))

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
