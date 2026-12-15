module
public import OpenTuring.SetTheory.Supported.TypedBijectionConditions

/-! Local congruence for represented relation data. The surrounding
contexts and their definable presentations may differ; the relation tests
depend only on the four displayed stages, relation and frame objects. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedBijections
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
variable {levels otherLevels : Fin 4 → V → V} {frame otherFrame graph otherGraph : V → V}
variable {context otherContext : V}

theorem namedObject_congr (stages : ∀ i, levels i context = otherLevels i otherContext)
    (frames : frame context = otherFrame otherContext) (left : Bool) :
    namedObject ladder top levels frame left context =
      namedObject ladder top otherLevels otherFrame left otherContext := by
  simp only [namedObject,stages,frames]

theorem members_congr (stages : ∀ i, levels i context = otherLevels i otherContext)
    (frames : frame context = otherFrame otherContext) (left : Bool) :
    members ladder top levels frame left context =
      members ladder top otherLevels otherFrame left otherContext := by
  unfold members
  rw [namedObject_congr ladder top stages frames,stages]

theorem edge_congr (stages : ∀ i, levels i context = otherLevels i otherContext)
    (graphs : graph context = otherGraph otherContext) (first second : V) :
    Edge ladder top levels graph context first second ↔
      Edge ladder top otherLevels otherGraph otherContext first second := by
  simp only [Edge,pointPair,stages,graphs]

theorem framed_congr (stages : ∀ i, levels i context = otherLevels i otherContext)
    (frames : frame context = otherFrame otherContext) :
    Framed ladder top levels frame context ↔ Framed ladder top otherLevels otherFrame otherContext := by
  unfold Framed
  rw [frames,namedObject_congr ladder top stages frames,namedObject_congr ladder top stages frames]
  simp only [stages]

theorem condition_congr (stages : ∀ i, levels i context = otherLevels i otherContext)
    (frames : frame context = otherFrame otherContext) (graphs : graph context = otherGraph otherContext)
    (flag : Fin 3) :
    Condition ladder top levels graph frame flag context ↔
      Condition ladder top otherLevels otherGraph otherFrame flag otherContext := by
  have edges : Edge ladder top levels graph context = Edge ladder top otherLevels otherGraph otherContext := by
    funext first second
    exact propext (edge_congr ladder top stages graphs first second)
  unfold Condition
  rw [members_congr ladder top stages frames,members_congr ladder top stages frames,edges]

theorem flag_congr (stages : ∀ i, levels i context = otherLevels i otherContext)
    (frames : frame context = otherFrame otherContext) (graphs : graph context = otherGraph otherContext)
    (flag : Fin 3) :
    Flag ladder top levels graph frame flag context ↔
      Flag ladder top otherLevels otherGraph otherFrame flag otherContext :=
  and_congr (framed_congr ladder top stages frames) (condition_congr ladder top stages frames graphs flag)

end OpenTuring.SetTheory.Supported.Tower.TypedBijections
