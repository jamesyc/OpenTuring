module
public import OpenTuring.SetTheory.Supported.SmallMatches
public import OpenTuring.SetTheory.Supported.Extension

/-! Finite dependency extension with all new images in a smaller closed
pool.  The graph itself stays in the ambient pool. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Hulls OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def SmallState (small pool books level graph : V) : Prop :=
  graph ∈ pool ∧ PartialIso pool books level graph ∧ InternallyFinite graph ∧ range graph ⊆ tokens small level

theorem smallState_defined (small pool books level : V) : ℒₛₑₜ-predicate[V] (SmallState small pool books level) := by
  let _ := partialIso_parameter_defined pool books level
  let _ := internallyFinite_defined (V := V)
  unfold SmallState
  definability

theorem small_ready_extension {order : DefinableGlobalWellOrder V}
    {small pool books level graph source : V}
    (closed : ClosedPool order pool) (index : level ∈ pool)
    (smallClosed : ClosedPool order small) (smallIndex : level ∈ small) (included : small ⊆ pool)
    (codes : LowerCodesIn small books level) (state : SmallState small pool books level graph)
    (typed : TokenAt pool level source) (covered : coordinateChildren pool books level source ⊆ domain graph) :
    ∃ next, SmallState small pool books level next ∧ graph ⊆ next ∧ source ∈ domain next := by
  by_cases present : source ∈ domain graph
  · exact ⟨graph, state, subset_refl graph, present⟩
  obtain ⟨target, targetIn, matched, targetNew⟩ := ready_match_in_small closed index smallClosed smallIndex included codes
    state.2.1 state.2.2.1 state.2.2.2 typed covered
  have targetSmall := matched.targetType.restrict_of_mem smallClosed smallIndex targetIn
  have newImages : range (insert (⟨source, target⟩ₖ : V) graph) ⊆ tokens small level := by
    rw [range_insert]
    intro point member
    exact (mem_insert.mp member).elim
      (fun same => same.symm ▸ (mem_tokens small level target).mpr targetSmall) (state.2.2.2 point)
  refine ⟨insert (⟨source, target⟩ₖ : V) graph,
    ⟨closed.insert state.1 (closed.orderedPair (typed.in_closedPool closed) (included target targetIn)),
      state.2.1.insert matched present targetNew, state.2.2.1.insert _, newImages⟩,
    fun _ member => mem_insert.mpr (.inr member), ?_⟩
  rw [domain_insert]
  exact mem_insert.mpr (.inl rfl)

theorem small_extension {order : DefinableGlobalWellOrder V}
    {small pool books level graph source : V}
    (closed : ClosedPool order pool) (index : level ∈ pool)
    (smallClosed : ClosedPool order small) (smallIndex : level ∈ small) (included : small ⊆ pool)
    (codes : LowerCodesIn small books level) (state : SmallState small pool books level graph)
    (typed : TokenAt pool level source) :
    ∃ next, SmallState small pool books level next ∧ graph ⊆ next ∧ source ∈ domain next := by
  apply (tokenParentSystem closed index books).extension (SmallState small pool books level) (smallState_defined ..)
    (fun first second : V => first ⊆ second) (by definability)
    (fun _ => subset_refl _) (fun one two => subset_trans one two)
    (fun current token : V => token ∈ domain current) (by definability)
    (fun extension present => domain_mono extension _ present) ?_
    source ((mem_tokens pool level source).mpr typed) graph state
  intro point member current good covered
  exact small_ready_extension closed index smallClosed smallIndex included codes good
    ((mem_tokens pool level point).mp member) covered

theorem small_finite_extension {order : DefinableGlobalWellOrder V}
    {small pool books level graph requirements : V}
    (closed : ClosedPool order pool) (index : level ∈ pool)
    (smallClosed : ClosedPool order small) (smallIndex : level ∈ small) (included : small ⊆ pool)
    (codes : LowerCodesIn small books level) (state : SmallState small pool books level graph)
    (finite : InternallyFinite requirements) (typed : ∀ token ∈ requirements, TokenAt pool level token) :
    ∃ next, SmallState small pool books level next ∧ graph ⊆ next ∧ requirements ⊆ domain next := by
  apply finite_extension finite (SmallState small pool books level) (smallState_defined ..)
    (fun first second : V => first ⊆ second) (by definability)
    (fun _ => subset_refl _) (fun one two => subset_trans one two)
    (fun current token : V => token ∈ domain current) (by definability)
    (fun extension present => domain_mono extension _ present) ?_ graph state
  intro point member current good
  exact small_extension closed index smallClosed smallIndex included codes good (typed point member)

end OpenTuring.SetTheory.Supported
