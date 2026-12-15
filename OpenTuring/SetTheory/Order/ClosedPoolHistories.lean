module
public import OpenTuring.SetTheory.Order.ClosedPoolOrder
public import OpenTuring.SetTheory.Order.ClosedPoolOperations
public import OpenTuring.SetTheory.Order.OrdinalCardinal
public import OpenTuring.SetTheory.Graphs.FunctionFamilies

/-! Range bounds for an ordinal history indexed by a closed pool's
well-order.  Pulling the history back to the actual predecessor segment
avoids assuming that its ordinal index or its graph belongs to the pool. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order.ClosedPool

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Collapse

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem ordinal_history_range {order : DefinableGlobalWellOrder V} {pool graph vertex index history : V}
    {height : Ordinal V} (closed : ClosedPool order pool)
    (collapse : MostowskiCollapse pool order.relation (height : V) graph)
    (atIndex : (⟨vertex, index⟩ₖ : V) ∈ graph) (sequence : Seq history) (length : lh history = index)
    (values : ∀ i ∈ index, znth history i ∈ pool) : SetTheory.range history ∈ pool := by
  let _ := IsFunction.of_mem collapse.function
  have vertexIn := (mem_of_mem_functions collapse.function atIndex).1
  have indexIn := (mem_of_mem_functions collapse.function atIndex).2
  let read (point : V) := znth history (value graph point)
  have readDefined : ℒₛₑₜ-function₁[V] read := by unfold read; definability
  have before (point : V) (member : point ∈ order.segment vertex) :
      value graph point ∈ index := by
    have earlier := (order.segment_spec point vertex).mp member
    have pointIn := closed.initial vertexIn earlier
    exact (collapse.reflects point vertex (value graph point) index
      (function_value_entry collapse.function pointIn) atIndex).2.mp earlier
  let pulled := functionGraphOver (order.segment vertex) read readDefined
  have function : pulled ∈ pool ^ order.segment vertex :=
    functionGraphOver_function _ _ read readDefined (fun point member => values _ (before point member))
  have same : SetTheory.range pulled = SetTheory.range history := by
    apply mem_ext_iff.mpr
    intro y
    constructor
    · intro member
      obtain ⟨point, edge⟩ := mem_range_iff.mp member
      obtain ⟨pointIn, output⟩ := (functionGraphOver_apply _ read readDefined point y).mp edge
      rw [output]
      exact mem_range_of_kpair_mem (sequence.znth (length.symm ▸ before point pointIn))
    · intro member
      obtain ⟨i, edge⟩ := mem_range_iff.mp member
      have below : i ∈ index := length ▸ sequence.lt_lh_of_mem edge
      have inHeight : i ∈ (height : V) := height.ordinal.transitive index indexIn i below
      obtain ⟨point, atPoint⟩ := mem_range_iff.mp (collapse.onto.symm ▸ inHeight)
      have inSegment : point ∈ order.segment vertex := (order.segment_spec point vertex).mpr
        ((collapse.reflects point vertex i index atPoint atIndex).2.mpr below)
      have selected : value graph point = i := value_of_entry atPoint
      apply mem_range_of_kpair_mem
      apply (functionGraphOver_apply _ read readDefined point y).mpr
      exact ⟨inSegment, by unfold read; rw [selected]; exact (sequence.znth_eq_of_mem edge).symm⟩
  exact same ▸ closed.range (closed.segments vertex vertexIn) function

end OpenTuring.SetTheory.Order.ClosedPool
