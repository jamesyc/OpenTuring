module
public import OpenTuring.SetTheory.Supported.TypedPairProjections
public import OpenTuring.SetTheory.Graphs.BijectionConditions
import Mathlib.Tactic.FinCases

/-! Bijection conditions on the restriction of a typed relation to two
named sets. A represented context supplies four stages, a relation object,
and an ordered pair of the source and target objects. No condition is
imposed on additional members of the relation object. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedBijections
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs
open TypedRelations RelationBijection

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
variable (levels : Fin 4 → V → V) (graph frame : V → V)

noncomputable def namedObject (left : Bool) (context : V) : V :=
  pairProjection ladder top left (levels 1 context) (levels 2 context) (levels 3 context) (frame context)

noncomputable def members (left : Bool) (context : V) : V :=
  objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
    (namedObject ladder top levels frame left context) (levels 0 context)

noncomputable def pointPair (context first second : V) : V :=
  orderedObject ladder top (levels 0 context) (levels 1 context) (levels 2 context) first second

def Edge (context first second : V) : Prop :=
  pointPair ladder top levels context first second ∈
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top) (graph context) (levels 2 context)

def Framed (context : V) : Prop :=
  frame context = orderedObject ladder top (levels 1 context) (levels 2 context) (levels 3 context)
    (namedObject ladder top levels frame true context) (namedObject ladder top levels frame false context)

def Condition (flag : Fin 3) (context : V) : Prop :=
  ![Total (members ladder top levels frame true context) (members ladder top levels frame false context)
      (Edge ladder top levels graph context),
    Onto (members ladder top levels frame true context) (members ladder top levels frame false context)
      (Edge ladder top levels graph context),
    ReflectsEquality (members ladder top levels frame true context) (members ladder top levels frame false context)
      (Edge ladder top levels graph context)] flag

def Flag (flag : Fin 3) (context : V) : Prop :=
  Framed ladder top levels frame context ∧ Condition ladder top levels graph frame flag context

variable (levelsDefined : ∀ i, ℒₛₑₜ-function₁[V] (levels i))
variable (graphDefined : ℒₛₑₜ-function₁[V] graph) (frameDefined : ℒₛₑₜ-function₁[V] frame)

include levelsDefined frameDefined in
theorem namedObject_defined (left : Bool) :
    ℒₛₑₜ-function₁[V] (namedObject ladder top levels frame left) :=
  Language.DefinableFunction₄.comp (hF := pairProjection_defined ladder top left)
    (levelsDefined 1) (levelsDefined 2) (levelsDefined 3) frameDefined

include levelsDefined frameDefined in
theorem members_defined (left : Bool) : ℒₛₑₜ-function₁[V] (members ladder top levels frame left) :=
  Language.DefinableFunction₂.comp
    (hF := objectExtension_uniform_defined (pool ladder top) (books ladder top) (decoders ladder top))
    (namedObject_defined ladder top levels frame levelsDefined frameDefined left) (levelsDefined 0)

include levelsDefined in
theorem pointPair_defined : ℒₛₑₜ-function₃[V] (pointPair ladder top levels) :=
  Language.DefinableFunction₅.comp (hF := ordered_uniform_defined ladder top)
    (Language.DefinableFunction₁.comp (hF := levelsDefined 0) (Language.DefinableFunction.projection 0))
    (Language.DefinableFunction₁.comp (hF := levelsDefined 1) (Language.DefinableFunction.projection 0))
    (Language.DefinableFunction₁.comp (hF := levelsDefined 2) (Language.DefinableFunction.projection 0))
    (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 2)

include levelsDefined graphDefined in
theorem edge_defined : ℒₛₑₜ-relation₃[V] (Edge ladder top levels graph) := by
  apply Language.DefinableRel.comp (P := fun first second : V => first ∈ second) (hP := by definability)
    (pointPair_defined ladder top levels levelsDefined)
  exact Language.DefinableFunction₂.comp
    (hF := objectExtension_uniform_defined (pool ladder top) (books ladder top) (decoders ladder top))
    (Language.DefinableFunction₁.comp (hF := graphDefined) (Language.DefinableFunction.projection 0))
    (Language.DefinableFunction₁.comp (hF := levelsDefined 2) (Language.DefinableFunction.projection 0))

include levelsDefined frameDefined in
theorem framed_defined : ℒₛₑₜ-predicate[V] (Framed ladder top levels frame) :=
  Language.DefinableRel.comp frameDefined
    (Language.DefinableFunction₅.comp (hF := ordered_uniform_defined ladder top)
      (levelsDefined 1) (levelsDefined 2) (levelsDefined 3)
      (namedObject_defined ladder top levels frame levelsDefined frameDefined true)
      (namedObject_defined ladder top levels frame levelsDefined frameDefined false))

include levelsDefined graphDefined frameDefined in
theorem condition_defined (flag : Fin 3) :
    ℒₛₑₜ-predicate[V] (Condition ladder top levels graph frame flag) := by
  fin_cases flag
  · exact total_uniform_defined (members_defined ladder top levels frame levelsDefined frameDefined true)
      (members_defined ladder top levels frame levelsDefined frameDefined false)
      (edge_defined ladder top levels graph levelsDefined graphDefined)
  · exact onto_uniform_defined (members_defined ladder top levels frame levelsDefined frameDefined true)
      (members_defined ladder top levels frame levelsDefined frameDefined false)
      (edge_defined ladder top levels graph levelsDefined graphDefined)
  · exact reflects_uniform_defined (members_defined ladder top levels frame levelsDefined frameDefined true)
      (members_defined ladder top levels frame levelsDefined frameDefined false)
      (edge_defined ladder top levels graph levelsDefined graphDefined)

include levelsDefined graphDefined frameDefined in
theorem flag_defined (flag : Fin 3) :
    ℒₛₑₜ-predicate[V] (Flag ladder top levels graph frame flag) :=
  (framed_defined ladder top levels frame levelsDefined frameDefined).and
    (condition_defined ladder top levels graph frame levelsDefined graphDefined frameDefined flag)

theorem members_typed {context : V} (slice : ProperSlice top (fun i => levels i context)) (left : Bool) :
    members ladder top levels frame left context ⊆ value (types ladder top) (levels 0 context) :=
  extension_typed ladder top (slice.bounded 1) (slice.proper 1) (slice.proper 0)
    (slice.below (show NextSort (0 : Fin 4) 1 from rfl))
    (pairProjection_mem ladder top left (slice.bounded 1) (slice.proper 1) _ _ _)

theorem namedObject_at_pair {context first second : V}
    (slice : ProperSlice top (fun i => levels i context))
    (firstIn : first ∈ value (types ladder top) (levels 1 context))
    (secondIn : second ∈ value (types ladder top) (levels 1 context))
    (shape : frame context = orderedObject ladder top (levels 1 context) (levels 2 context) (levels 3 context) first second)
    (left : Bool) : namedObject ladder top levels frame left context = if left then first else second := by
  have small : ProperSlice top ![levels 1 context,levels 2 context,levels 3 context] := {
    bounded := by intro i; fin_cases i <;> exact slice.bounded _
    proper := by intro i; fin_cases i <;> exact slice.proper _
    increases := by
      intro i
      fin_cases i
      · exact slice.below (show NextSort (1 : Fin 4) 2 from rfl)
      · exact slice.below (show NextSort (2 : Fin 4) 3 from rfl) }
  unfold namedObject
  rw [shape]
  cases left
  · exact pairProjection_second ladder top small firstIn secondIn
  · exact pairProjection_first ladder top small firstIn secondIn

theorem framed_at_pair {context first second : V}
    (slice : ProperSlice top (fun i => levels i context))
    (firstIn : first ∈ value (types ladder top) (levels 1 context))
    (secondIn : second ∈ value (types ladder top) (levels 1 context))
    (shape : frame context = orderedObject ladder top (levels 1 context) (levels 2 context) (levels 3 context) first second) :
    Framed ladder top levels frame context := by
  unfold Framed
  rw [namedObject_at_pair ladder top levels frame slice firstIn secondIn shape true,
    namedObject_at_pair ladder top levels frame slice firstIn secondIn shape false]
  exact shape

end OpenTuring.SetTheory.Supported.Tower.TypedBijections
