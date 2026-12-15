module
public import OpenTuring.SetTheory.Classes.ConstructibleHereditary
public import OpenTuring.SetTheory.Order.GlobalSelection
public import OpenTuring.SetTheory.Graphs.FunctionFamilies

/-! Regularity bounds represented families in an uncountable
constructible successor level.  The family and the selected appearance
ordinals are actual internal function graphs. -/
@[expose] public section

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem constructible_stage_in_successor {k a : V} (infinite : (ω : V) ⊆ k)
    (index : a ∈ successorCardinal k) :
    relativeConstructibleStage (∅ : V) a ∈
      relativeConstructibleStage (∅ : V) (successorCardinal k) := by
  let alpha := ((successorCardinal_ordinal k).of_mem index).toOrdinal
  have next := (successorCardinal_initial k).successor_below
    ((successorCardinal_ordinal k).transitive ω (omega_mem_successorCardinal infinite)) index
  apply stages_monotone (∅ : V) (successorCardinal_ordinal k).toOrdinal
    (SetTheory.succ a) next
  rw [show SetTheory.succ a = (alpha.succ : V) from rfl, stage_successor]
  exact stage_mem_definable _

theorem constructible_successor_range_bound (order : DefinableGlobalWellOrder V)
    (constructible : ∀ x : V, RelativeConstructible ∅ x) {k domain graph : V}
    (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k)
    (domainIn : domain ∈ relativeConstructibleStage (∅ : V) (successorCardinal k))
    (function : graph ∈ relativeConstructibleStage (∅ : V) (successorCardinal k) ^ domain) :
    ∃ bound ∈ relativeConstructibleStage (∅ : V) (successorCardinal k), range graph ⊆ bound := by
  let height := (successorCardinal_ordinal k).toOrdinal
  let appears (x a : V) := a ∈ successorCardinal k ∧
    value graph x ∈ relativeConstructibleStage (∅ : V) a
  have appearsDefined : ℒₛₑₜ-relation[V] appears := by
    let stageDef := (relativeConstructibleStage_defines (V := V)).to_definable
    unfold appears
    definability
  have populated (x : V) (inside : x ∈ domain) : ∃ a, appears x a := by
    exact (mem_stage_limit (∅ : V) height (successorCardinal_nonzero infinite)
      (successorCardinal_limit infinite) _).mp
        (mem_of_mem_functions function (function_value_entry function inside)).2
  let choose := order.select appears appearsDefined
  have chooseDefined : ℒₛₑₜ-function₁[V] choose := order.select_defined appearsDefined
  have selected (x : V) (inside : x ∈ domain) : appears x (choose x) :=
    order.select_spec appearsDefined x (populated x inside)
  let choices := functionGraphOver domain choose chooseDefined
  have choicesFunction : choices ∈ successorCardinal k ^ domain :=
    functionGraphOver_function domain (successorCardinal k) choose chooseDefined
      (fun x inside => (selected x inside).1)
  have small : domain ≤# k :=
    ((mem_constructibleSuccessor_iff order constructible ordinal infinite).mp domainIn).cardLE
  obtain ⟨b, bIn, bounded⟩ := order.successorCardinal_range_bound ordinal infinite small choicesFunction
  refine ⟨relativeConstructibleStage (∅ : V) b, constructible_stage_in_successor infinite bIn, ?_⟩
  intro y inRange
  obtain ⟨x, edge⟩ := mem_range_iff.mp inRange
  have xIn : x ∈ domain := (mem_of_mem_functions function edge).1
  have chosenBelow : choose x ∈ b := by
    have chosenEdge : (⟨x, choose x⟩ₖ : V) ∈ choices :=
      (functionGraphOver_apply domain choose chooseDefined x _).mpr ⟨xIn, rfl⟩
    letI := IsFunction.of_mem choicesFunction
    simpa only [value_of_entry chosenEdge] using bounded x xIn
  have image : value graph x = y := by
    letI := IsFunction.of_mem function
    exact value_of_entry edge
  exact image ▸ stages_monotone (∅ : V)
    ((successorCardinal_ordinal k).of_mem bIn).toOrdinal (choose x) chosenBelow _
    (selected x xIn).2

end OpenTuring.SetTheory.Classes
