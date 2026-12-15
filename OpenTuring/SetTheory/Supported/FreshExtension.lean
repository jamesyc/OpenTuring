module
public import OpenTuring.SetTheory.Supported.FreshOver
public import OpenTuring.SetTheory.Supported.Extension
public import OpenTuring.SetTheory.Order.FiniteGraphs

/-! Fresh finite diagrams are built by internal finite dependency
extension.  Every invariant used by the induction has a membership-language
definition, and the ready step is the actual genericity construction. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Hulls OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def FreshState (pool books level base outside graph : V) : Prop :=
  graph ∈ pool ∧ PartialIso pool books level graph ∧ InternallyFinite graph ∧ FreshOver base outside graph

theorem freshState_defined (pool books level base outside : V) :
    ℒₛₑₜ-predicate[V] (FreshState pool books level base outside) := by
  let _ := partialIso_parameter_defined pool books level
  let _ := internallyFinite_defined (V := V)
  let _ := freshOver_defined (V := V)
  unfold FreshState
  definability

theorem fresh_ready_extension {order : DefinableGlobalWellOrder V}
    {pool books level base outside graph source : V}
    (closed : ClosedPool order pool) (index : level ∈ pool)
    (state : FreshState pool books level base outside graph) (typed : TokenAt pool level source)
    (covered : coordinateChildren pool books level source ⊆ domain graph)
    (outsideIn : outside ∈ pool) (outsideType : ∀ token ∈ outside, TokenAt pool level token) :
    ∃ next, FreshState pool books level base outside next ∧ graph ⊆ next ∧ source ∈ domain next := by
  by_cases present : source ∈ domain graph
  · exact ⟨graph, state, subset_refl graph, present⟩
  obtain ⟨target, targetIn, matched, targetNew, free⟩ :=
    fresh_match_exists closed index state.1 state.2.1 typed covered outsideIn outsideType
  have targetFree := free.rebase (state.2.2.2.range_inter state.2.1.function)
  refine ⟨insert (⟨source, target⟩ₖ : V) graph,
    ⟨closed.insert state.1 (closed.orderedPair (typed.in_closedPool closed) targetIn),
      state.2.1.insert matched present targetNew, state.2.2.1.insert _, state.2.2.2.insert targetFree⟩,
    fun _ member => mem_insert.mpr (.inr member), ?_⟩
  rw [domain_insert]
  exact mem_insert.mpr (.inl rfl)

theorem fresh_extension {order : DefinableGlobalWellOrder V}
    {pool books level base outside graph source : V}
    (closed : ClosedPool order pool) (index : level ∈ pool)
    (state : FreshState pool books level base outside graph) (typed : TokenAt pool level source)
    (outsideIn : outside ∈ pool) (outsideType : ∀ token ∈ outside, TokenAt pool level token) :
    ∃ next, FreshState pool books level base outside next ∧ graph ⊆ next ∧ source ∈ domain next := by
  apply (tokenParentSystem closed index books).extension
    (FreshState pool books level base outside) (freshState_defined ..)
    (fun first second : V => first ⊆ second) (by definability)
    (fun _ => subset_refl _) (fun one two => subset_trans one two)
    (fun current token : V => token ∈ domain current) (by definability)
    (fun extension present => domain_mono extension _ present) ?_
    source ((mem_tokens pool level source).mpr typed) graph state
  intro token member current good covered
  exact fresh_ready_extension closed index good ((mem_tokens pool level token).mp member)
    covered outsideIn outsideType

theorem fresh_finite_extension {order : DefinableGlobalWellOrder V}
    {pool books level base outside graph requirements : V}
    (closed : ClosedPool order pool) (index : level ∈ pool)
    (state : FreshState pool books level base outside graph)
    (finite : InternallyFinite requirements) (typed : ∀ token ∈ requirements, TokenAt pool level token)
    (outsideIn : outside ∈ pool) (outsideType : ∀ token ∈ outside, TokenAt pool level token) :
    ∃ next, FreshState pool books level base outside next ∧ graph ⊆ next ∧ requirements ⊆ domain next := by
  apply finite_extension finite (FreshState pool books level base outside) (freshState_defined ..)
    (fun first second : V => first ⊆ second) (by definability)
    (fun _ => subset_refl _) (fun one two => subset_trans one two)
    (fun current token : V => token ∈ domain current) (by definability)
    (fun extension present => domain_mono extension _ present) ?_ graph state
  intro token member current good
  exact fresh_extension closed index good (typed token member) outsideIn outsideType

end OpenTuring.SetTheory.Supported
