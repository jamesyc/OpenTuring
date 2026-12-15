module
public import OpenTuring.SetTheory.Supported.Extension

/-! Actual forward and inverse extension in the same closed pool. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem partialIso_twoSided_extension {order : DefinableGlobalWellOrder V} {pool books level source graph : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (graphIn : graph ∈ pool)
    (iso : PartialIso pool books level graph) (typed : TokenAt pool level source) :
    ∃ next ∈ pool, PartialIso pool books level next ∧ graph ⊆ next ∧
      source ∈ domain next ∧ source ∈ range next := by
  obtain ⟨middle, middleIn, middleIso, firstIncluded, firstCovered⟩ :=
    partialIso_extension closed index graphIn iso typed
  obtain ⟨last, lastIn, lastIso, reversedIncluded, secondCovered⟩ :=
    partialIso_extension closed index (closed.reverseGraph middleIn) middleIso.reverse typed
  have middleIncluded : middle ⊆ reverseGraph last := by
    have h := reverseGraph_mono reversedIncluded
    rwa [reverseGraph_involution middleIso.function] at h
  refine ⟨reverseGraph last, closed.reverseGraph lastIn, lastIso.reverse,
    subset_trans firstIncluded middleIncluded, domain_mono middleIncluded _ firstCovered, ?_⟩
  simpa only [range_reverseGraph] using secondCovered

end OpenTuring.SetTheory.Supported
