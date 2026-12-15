module
public import OpenTuring.SetTheory.Supported.SingletonCoordinates
public import OpenTuring.SetTheory.Supported.AlternateExtensions

/-! A label in an alternate reservoir becomes coloured on its two-level
path. The upper automorphism therefore transports its actual descriptor
slot by the appropriate lower derivative. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem label_slot_coloured {order : DefinableGlobalWellOrder V}
    {pool books level beta delta label code tuple : V} (closed : ClosedPool order pool)
    (index : level ∈ pool) (ordinal : IsOrdinal level) (betaBelow : beta ∈ level)
    (deltaBelow : delta ∈ level) (proper : delta ≠ 0) (different : beta ≠ delta)
    (labelIn : label ∈ Pool.labels pool) (reservoir : Pool.reservoir label = (⟨beta, delta⟩ₖ : V))
    (slot : Pool.slot label = (⟨code, tuple⟩ₖ : V)) (descriptor : Descriptor pool books beta code tuple) :
    ParentData (raiseToken (⟨label, ({delta} : V)⟩ₖ : V) level) beta delta code tuple ({level} : V) ∧
      Coloured pool books level (raiseToken (⟨label, ({delta} : V)⟩ₖ : V) level) := by
  have deltaOrdinal : IsOrdinal delta := by let _ := ordinal; exact IsOrdinal.of_mem deltaBelow
  have labelData := (Pool.mem_labels ..).mp labelIn
  have oldTyped := TokenAt.code closed (closed.transitive.transitive _ index _ deltaBelow)
    labelData.1 (PathAt.singleton deltaOrdinal proper) (Or.inr labelData.2)
    (fun zero => (proper zero).elim)
  have data : ParentData (raiseToken (⟨label, ({delta} : V)⟩ₖ : V) level)
      beta delta code tuple ({level} : V) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [raiseToken_path, tokenPath_pair] using
        (raisedSingleton_minimum deltaOrdinal proper ordinal deltaBelow).symm
    · simpa only [raiseToken_path, tokenPath_pair] using
        (raisedSingleton_tail deltaOrdinal proper ordinal deltaBelow).symm
    · simpa only [raiseToken_vertex, tokenVertex_pair] using reservoir
    · simpa only [raiseToken_vertex, tokenVertex_pair] using slot
  refine ⟨data, raiseToken_typed closed oldTyped ordinal deltaBelow index, ?_,
    beta, delta, code, tuple, ({level} : V), data,
    ⟨level, mem_singleton_iff.mpr rfl⟩, different, ?_, descriptor⟩
  · simpa only [raiseToken_vertex, tokenVertex_pair] using labelData.2
  · simpa only [pathMinimum, sInter_singleton] using betaBelow

theorem Automorphism.label_slot_transport {order : DefinableGlobalWellOrder V}
    {pool books level graph beta delta label target code tuple : V}
    (auto : Automorphism pool books level graph) (closed : ClosedPool order pool)
    (index : level ∈ pool) (ordinal : IsOrdinal level) (betaBelow : beta ∈ level)
    (deltaBelow : delta ∈ level) (proper : delta ≠ 0) (different : beta ≠ delta)
    (reservoir : Pool.reservoir label = (⟨beta, delta⟩ₖ : V))
    (slot : Pool.slot label = (⟨code, tuple⟩ₖ : V)) (descriptor : Descriptor pool books beta code tuple)
    (labelEdge : (⟨label, target⟩ₖ : V) ∈ Supported.labelDerivative pool delta (Supported.derivative pool delta level graph)) :
    Pool.reservoir target = (⟨beta, delta⟩ₖ : V) ∧
      ∃ mapped, Descriptor pool books beta code mapped ∧
        Pool.slot target = (⟨code, mapped⟩ₖ : V) ∧ MapsTuple (Supported.derivative pool beta level graph) tuple mapped := by
  have deltaOrdinal : IsOrdinal delta := by let _ := ordinal; exact IsOrdinal.of_mem deltaBelow
  have labelData := (labelDerivative_entry ..).mp labelEdge
  have upperEdge := ((derivative_entry ..).mp labelData.2.2).2.2
  obtain ⟨sourceData, sourceColoured⟩ := label_slot_coloured closed index ordinal betaBelow deltaBelow proper
    different labelData.1 reservoir slot descriptor
  have sourceCanonical := sourceData.canonical
  have targetColoured := (auto.colours upperEdge).mp sourceColoured
  have targetParameters := targetColoured.parameters
  have preserved := (auto.data _ _ upperEdge).2.2.2 sourceColoured
  have targetSource : colourSource (raiseToken (⟨target, ({delta} : V)⟩ₖ : V) level) = beta :=
    (sourceCanonical.1.trans preserved.1).symm
  have targetCode : colourCode (raiseToken (⟨target, ({delta} : V)⟩ₖ : V) level) = code :=
    (sourceCanonical.2.2.1.trans preserved.2.1).symm
  have targetMinimum : pathMinimum (tokenPath (raiseToken (⟨target, ({delta} : V)⟩ₖ : V) level)) = delta := by
    simpa only [raiseToken_path, tokenPath_pair] using raisedSingleton_minimum deltaOrdinal proper ordinal deltaBelow
  have targetTail : pathTail (tokenPath (raiseToken (⟨target, ({delta} : V)⟩ₖ : V) level)) = ({level} : V) := by
    simpa only [raiseToken_path, tokenPath_pair] using raisedSingleton_tail deltaOrdinal proper ordinal deltaBelow
  let mapped := colourArguments (raiseToken (⟨target, ({delta} : V)⟩ₖ : V) level)
  have mappedDescriptor : Descriptor pool books beta code mapped := by
    simpa only [targetSource, targetCode] using targetParameters.2.2.2.2
  have mappedSlot : Pool.slot target = (⟨code, mapped⟩ₖ : V) := by
    simpa only [raiseToken_vertex, tokenVertex_pair, targetCode] using targetParameters.1.2.2.2
  refine ⟨?_, mapped, mappedDescriptor, mappedSlot, ?_⟩
  · simpa only [raiseToken_vertex, tokenVertex_pair, targetSource, targetMinimum] using targetParameters.1.2.2.1
  · have sourceCoordinates : parentCoordinates pool (raiseToken (⟨label, ({delta} : V)⟩ₖ : V) level) =
        coordinateTuple pool beta ({level} : V) tuple := by
      rw [parentCoordinates, ← sourceCanonical.1, ← sourceCanonical.2.2.2.1, ← sourceCanonical.2.2.2.2]
    have targetCoordinates : parentCoordinates pool (raiseToken (⟨target, ({delta} : V)⟩ₖ : V) level) =
        coordinateTuple pool beta ({level} : V) mapped := by
      rw [parentCoordinates, targetSource, targetTail]
    have upperMaps := preserved.2.2
    rw [sourceCoordinates, targetCoordinates] at upperMaps
    have sourceLift := coordinateTuple_singleton_spec closed index ordinal betaBelow descriptor.tuple
    have targetLift := coordinateTuple_singleton_spec closed index ordinal betaBelow mappedDescriptor.tuple
    have lengths := sourceLift.2.1.symm.trans (upperMaps.2.2.1.trans targetLift.2.1)
    refine ⟨descriptor.tuple.sequence, mappedDescriptor.tuple.sequence, lengths, ?_⟩
    intro i member
    have targetMember := lengths ▸ member
    have edge := upperMaps.2.2.2 i (sourceLift.2.1.symm ▸ member)
    rw [sourceLift.2.2 i member, targetLift.2.2 i targetMember] at edge
    exact (derivative_readback (descriptor.tuple.entry member) (mappedDescriptor.tuple.entry targetMember)).mpr edge

end OpenTuring.SetTheory.Supported
