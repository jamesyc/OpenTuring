module
public import OpenTuring.SetTheory.Classes.Coded.Condensation
public import OpenTuring.SetTheory.Order.SuccessorLimits
public import OpenTuring.SetTheory.Order.HereditaryBounds

/-! Hereditary size exactly describes the constructible stage at an
uncountable successor cardinal of the constructible host. -/
@[expose] public section

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Collapse OpenTuring.SetTheory.Order
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem hereditaryBound_in_constructibleStage (order : DefinableGlobalWellOrder V)
    (constructible : ∀ x : V, RelativeConstructible ∅ x) {x k : V}
    (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k) (small : HereditaryBound x k) :
    ∃ height : Ordinal V, (height : V) ≤# k ∧ x ∈ relativeConstructibleStage (∅ : V) (height : V) := by
  obtain ⟨hull, height, graph, contains, _, heightSmall, collapse⟩ :=
    constructible_small_collapse order constructible ordinal infinite small
  have original := hereditaryCarrier_self x
  have xIn := contains x original
  have edge := collapse.value_entry xIn
  have fixed := collapse.fixes_transitive_subset (inferInstance :
    IsTransitive (TransitiveClosure.transClosure ({x} : V))) contains original edge
  exact ⟨height, heightSmall, fixed ▸ collapse.value_inside xIn⟩

theorem constructible_successor_stage_small (order : DefinableGlobalWellOrder V) {k a : V}
    (infinite : (ω : V) ⊆ k) (index : a ∈ successorCardinal k) :
    relativeConstructibleStage (∅ : V) a ≤# k := by
  obtain ⟨bound, boundIn, _, _, small⟩ := constructibleStage_small order
    (successorCardinal_ordinal k) (omega_mem_successorCardinal infinite) index
  exact small.trans (below_successorCardinal_cardLE boundIn)

theorem mem_constructibleSuccessor_iff (order : DefinableGlobalWellOrder V)
    (constructible : ∀ x : V, RelativeConstructible ∅ x) {x k : V}
    (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k) :
    x ∈ relativeConstructibleStage (∅ : V) (successorCardinal k) ↔ HereditaryBound x k := by
  let height := (successorCardinal_ordinal k).toOrdinal
  constructor
  · intro member
    obtain ⟨a, aIn, xIn⟩ := (mem_stage_limit (∅ : V) height
      (successorCardinal_nonzero infinite) (successorCardinal_limit infinite) x).mp member
    have aOrdinal := (successorCardinal_ordinal k).of_mem aIn
    exact HereditaryBound.of_transitive (stages_transitive (∅ : V) aOrdinal.toOrdinal) xIn
      (constructible_successor_stage_small order infinite aIn)
  · intro small
    obtain ⟨a, aSmall, xIn⟩ := hereditaryBound_in_constructibleStage order constructible ordinal infinite small
    exact stages_monotone (∅ : V) height (a : V) (ordinal_mem_successorCardinal a.ordinal aSmall) x xIn

theorem constructible_successor_subset_closed (order : DefinableGlobalWellOrder V)
    (constructible : ∀ x : V, RelativeConstructible ∅ x) {a b k : V}
    (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k)
    (aIn : a ∈ relativeConstructibleStage (∅ : V) (successorCardinal k)) (included : b ⊆ a) :
    b ∈ relativeConstructibleStage (∅ : V) (successorCardinal k) :=
  (mem_constructibleSuccessor_iff order constructible ordinal infinite).mpr
    (((mem_constructibleSuccessor_iff order constructible ordinal infinite).mp aIn).subset
      order ordinal infinite included)

end OpenTuring.SetTheory.Classes
