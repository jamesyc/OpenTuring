module
public import OpenTuring.SetTheory.Supported.ReadyExtension
public import OpenTuring.SetTheory.Hulls.FiniteExtension
public import OpenTuring.SetTheory.Hulls.DependentExtension
public import OpenTuring.SetTheory.Graphs.DirectedUnion

/-! Every represented closed partial isomorphism in the pool extends
to contain a prescribed token.  First-order vertex induction and actual
internal finite iteration put all coordinate dependencies in place first. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Hulls OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem partialIso_parameter_defined (pool books level : V) : ℒₛₑₜ-predicate[V] (PartialIso pool books level) := by
  let _ : ℒₛₑₜ-relation₄[V] (PartialIso : V → V → V → V → Prop) := partialIso_defined
  exact Language.DefinableRel₄.comp (P := PartialIso)
    (Language.DefinableFunction.const pool) (Language.DefinableFunction.const books)
    (Language.DefinableFunction.const level) (Language.DefinableFunction.projection 0)

theorem partialIso_finite_extension {pool books level requirements graph : V}
    (finite : InternallyFinite requirements)
    (each : ∀ token ∈ requirements, ∀ current ∈ pool, PartialIso pool books level current →
      ∃ next ∈ pool, PartialIso pool books level next ∧ current ⊆ next ∧ token ∈ domain next)
    (graphIn : graph ∈ pool) (iso : PartialIso pool books level graph) :
    ∃ next ∈ pool, PartialIso pool books level next ∧ graph ⊆ next ∧ requirements ⊆ domain next := by
  let State (current : V) := current ∈ pool ∧ PartialIso pool books level current
  have stateDefined : ℒₛₑₜ-predicate[V] State := by
    let _ := partialIso_parameter_defined pool books level
    unfold State
    definability
  have localStep : ∀ token ∈ requirements, ∀ current, State current →
      ∃ next, State next ∧ current ⊆ next ∧ token ∈ domain next := by
    intro token member current good
    obtain ⟨next, nextIn, nextIso, extension, contains⟩ := each token member current good.1 good.2
    exact ⟨next, ⟨nextIn, nextIso⟩, extension, contains⟩
  obtain ⟨next, good, extension, covers⟩ := finite_extension finite State stateDefined
    (fun first second : V => first ⊆ second) (by definability)
    (fun _ => subset_refl _) (fun one two => subset_trans one two)
    (fun current token : V => token ∈ domain current) (by definability)
    (fun extension present => domain_mono extension _ present) localStep graph ⟨graphIn, iso⟩
  exact ⟨next, good.1, good.2, extension, covers⟩

theorem partialIso_extension {order : DefinableGlobalWellOrder V} {pool books level source graph : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (graphIn : graph ∈ pool)
    (iso : PartialIso pool books level graph) (typed : TokenAt pool level source) :
    ∃ next ∈ pool, PartialIso pool books level next ∧ graph ⊆ next ∧ source ∈ domain next := by
  let State (current : V) := current ∈ pool ∧ PartialIso pool books level current
  have stateDefined : ℒₛₑₜ-predicate[V] State := by
    let _ := partialIso_parameter_defined pool books level
    unfold State
    definability
  have ready : ∀ token ∈ tokens pool level, ∀ current, State current →
      (∀ child ∈ coordinateChildren pool books level token, child ∈ domain current) →
      ∃ next, State next ∧ current ⊆ next ∧ token ∈ domain next := by
    intro token member current good covered
    obtain ⟨next, nextIn, nextIso, extension, contains⟩ :=
      ready_extension closed index good.1 good.2 ((mem_tokens pool level token).mp member) covered
    exact ⟨next, ⟨nextIn, nextIso⟩, extension, contains⟩
  obtain ⟨next, good, extension, covered⟩ := (tokenParentSystem closed index books).extension
    State stateDefined (fun first second : V => first ⊆ second) (by definability)
    (fun _ => subset_refl _) (fun one two => subset_trans one two)
    (fun current token : V => token ∈ domain current) (by definability)
    (fun extension present => domain_mono extension _ present) ready
    source ((mem_tokens pool level source).mpr typed) graph ⟨graphIn, iso⟩
  exact ⟨next, good.1, good.2, extension, covered⟩

end OpenTuring.SetTheory.Supported
