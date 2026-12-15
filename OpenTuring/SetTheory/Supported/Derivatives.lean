module
public import OpenTuring.SetTheory.Supported.DerivativeGraphs
public import OpenTuring.SetTheory.Supported.DerivativeColours

/-! Derivatives are actual automorphisms of the lower path structure.
Old colour data and all coordinate entries are preserved. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

namespace Automorphism

theorem derivative_paths {pool books old level graph source target : V}
    (auto : Automorphism pool books level graph) (above : old ∈ level)
    (entry : (⟨source,target⟩ₖ : V) ∈ derivative pool old level graph) :
    tokenPath source = tokenPath target := by
  obtain ⟨sourceTyped,targetTyped,raised⟩ := (derivative_entry ..).mp entry
  apply sourceTyped.path.raise_injective targetTyped.path above
  simpa only [raiseToken_path] using auto.paths raised

theorem derivative_atoms {pool books old level graph source target : V}
    (auto : Automorphism pool books level graph)
    (entry : (⟨source,target⟩ₖ : V) ∈ derivative pool old level graph) :
    Pool.IsAtom (tokenVertex source) ↔ Pool.IsAtom (tokenVertex target) := by
  simpa only [raiseToken_vertex] using auto.atoms ((derivative_entry ..).mp entry).2.2

theorem derivative_colours {order : DefinableGlobalWellOrder V}
    {pool books old level graph source target : V} (auto : Automorphism pool books level graph)
    (closed : ClosedPool order pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (above : old ∈ level) (entry : (⟨source,target⟩ₖ : V) ∈ derivative pool old level graph) :
    Coloured pool books old source ↔ Coloured pool books old target := by
  obtain ⟨sourceTyped,targetTyped,raised⟩ := (derivative_entry ..).mp entry
  have paths := auto.derivative_paths above entry
  constructor
  · intro coloured
    have parent := (auto.colours raised).mp (coloured.raise closed index ordinal above)
    have nonempty : IsNonempty (pathTail (tokenPath target)) := paths ▸ coloured.parameters.2.1
    exact parent.of_raise targetTyped coloured.proper ordinal above nonempty
  · intro coloured
    have parent := (auto.colours raised).mpr (coloured.raise closed index ordinal above)
    have nonempty : IsNonempty (pathTail (tokenPath source)) := paths.symm ▸ coloured.parameters.2.1
    exact parent.of_raise sourceTyped coloured.proper ordinal above nonempty

theorem derivative_coordinates {order : DefinableGlobalWellOrder V}
    {pool books old level graph source target : V} (auto : Automorphism pool books level graph)
    (closed : ClosedPool order pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (above : old ∈ level) (entry : (⟨source,target⟩ₖ : V) ∈ derivative pool old level graph)
    (coloured : Coloured pool books old source) :
    MapsTuple (derivative pool old level graph)
      (parentCoordinates pool source) (parentCoordinates pool target) := by
  have oldIndex := closed.transitive.transitive level index old above
  have targetColoured := (auto.derivative_colours closed index ordinal above entry).mp coloured
  have sourceTuple := coloured.coordinates_typed closed oldIndex
  have targetTuple := targetColoured.coordinates_typed closed oldIndex
  have sourceCoordinates := coloured.coordinates_raise closed oldIndex index ordinal above
  have targetCoordinates := targetColoured.coordinates_raise closed oldIndex index ordinal above
  have parent := auto.coordinates ((derivative_entry ..).mp entry).2.2
    (coloured.raise closed index ordinal above)
  have lengths : lh (parentCoordinates pool source) = lh (parentCoordinates pool target) :=
    sourceCoordinates.1.symm.trans (parent.2.2.1.trans targetCoordinates.1)
  refine ⟨sourceTuple.sequence,targetTuple.sequence,lengths,?_⟩
  intro i member
  have targetMember := lengths ▸ member
  have parentEntry := parent.2.2.2 i (sourceCoordinates.1.symm ▸ member)
  rw [sourceCoordinates.2 i member,targetCoordinates.2 i targetMember] at parentEntry
  exact (derivative_entry ..).mpr
    ⟨sourceTuple.entry member,targetTuple.entry targetMember,parentEntry⟩

theorem derivative_incidence {pool books old level graph : V}
    (auto : Automorphism pool books level graph) (above : old ∈ level) :
    PreservesIncidence (derivative pool old level graph) := by
  intro first second firstImage secondImage one two
  obtain ⟨firstTyped,firstImageTyped,firstRaised⟩ := (derivative_entry ..).mp one
  obtain ⟨secondTyped,secondImageTyped,secondRaised⟩ := (derivative_entry ..).mp two
  exact (raiseToken_incidence firstTyped secondTyped above).symm.trans
    ((auto.incidence _ _ _ _ firstRaised secondRaised).trans
      (raiseToken_incidence firstImageTyped secondImageTyped above))

theorem derivative {order : DefinableGlobalWellOrder V} {pool books old level graph : V}
    (auto : Automorphism pool books level graph) (closed : ClosedPool order pool)
    (index : level ∈ pool) (ordinal : IsOrdinal level) (above : old ∈ level) :
    Automorphism pool books old (Supported.derivative pool old level graph) := by
  have permutation := auto.derivative_permutation closed index ordinal above
  have oldIndex := closed.transitive.transitive level index old above
  have full := ClosedTokens.full closed oldIndex books
  refine ⟨⟨IsFunction.of_mem permutation.function,permutation.injective,
    permutation.domain_eq.symm ▸ full,permutation.onto.symm ▸ full,?_,
    auto.derivative_incidence above⟩,permutation.domain_eq,permutation.onto⟩
  intro source target entry
  refine ⟨auto.derivative_paths above entry,auto.derivative_atoms entry,
    auto.derivative_colours closed index ordinal above entry,?_⟩
  intro coloured
  have parentData := (auto.data _ _ ((derivative_entry ..).mp entry).2.2).2.2.2
    (coloured.raise closed index ordinal above)
  refine ⟨?_,?_,auto.derivative_coordinates closed index ordinal above entry coloured⟩
  · simpa only [colourSource_raise] using parentData.1
  · simpa only [colourCode_raise] using parentData.2.1

end Automorphism
end OpenTuring.SetTheory.Supported
