module
public import OpenTuring.SetTheory.Supported.RelationGraphSupports
public import OpenTuring.SetTheory.Supported.TypedOperationDefinability
public import OpenTuring.SetTheory.Supported.TypedRelationsComprehension

/-! Definability of actual singleton-valued typed graph edges. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order
open TypedRelations

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem singleton_graph_edge_defined (levels : Fin 5 → V) (graph : V) :
    ℒₛₑₜ-relation[V] (SingletonGraphEdge ladder top levels graph) := by
  unfold SingletonGraphEdge
  apply Language.DefinableRel.comp (P := fun point container : V => point ∈ container) (hP := by definability)
  · exact Language.DefinableFunction₅.comp (hF := ordered_uniform_defined ladder top)
      (Language.DefinableFunction.const (levels 1)) (Language.DefinableFunction.const (levels 2))
      (Language.DefinableFunction.const (levels 3)) (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction₁.comp (hF := singletonObject_at_defined (levels 0))
        (Language.DefinableFunction.projection 1))
  · exact Language.DefinableFunction.const _

end OpenTuring.SetTheory.Supported.Tower
