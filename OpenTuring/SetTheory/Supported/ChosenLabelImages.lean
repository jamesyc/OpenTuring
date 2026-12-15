module
public import OpenTuring.SetTheory.Supported.LabelTransport
public import OpenTuring.SetTheory.Supported.DecoderImages

/-! Exact transport of the labels selected for an alternate extension.
The reverse implication is derived from the inverse automorphism and
the already proved inverse equivariance of a bijective decoder action. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem ChosenLabel.transport {order : DefinableGlobalWellOrder V}
    {pool books decoder level graph images beta delta carrier X label target : V}
    (chosen : ChosenLabel pool books decoder beta delta X label)
    (auto : Automorphism pool books level graph) (closed : ClosedPool order pool)
    (index : level ∈ pool) (ordinal : IsOrdinal level) (betaBelow : beta ∈ level)
    (deltaBelow : delta ∈ level) (proper : delta ≠ 0) (different : beta ≠ delta)
    (decoding : Decoding pool books beta carrier decoder) (permutation : Permutation carrier images)
    (commutes : DecodingMaps pool books beta decoder (derivative pool beta level graph) images)
    (typed : X ⊆ carrier)
    (labelEdge : (⟨label, target⟩ₖ : V) ∈ labelDerivative pool delta (derivative pool delta level graph)) :
    ChosenLabel pool books decoder beta delta (image images X) target := by
  have sourceDescriptor := chosen.2.2.1
  obtain ⟨reservoir, mapped, descriptor, slot, maps⟩ := auto.label_slot_transport closed index ordinal
    betaBelow deltaBelow proper different chosen.2.1 sourceDescriptor.1 sourceDescriptor.2 labelEdge
  have sourceMember : ∃ object ∈ X,
      (⟨(⟨kpair.π₁ (Pool.slot label), kpair.π₂ (Pool.slot label)⟩ₖ : V), object⟩ₖ : V) ∈ decoder := by
    rw [← sourceDescriptor.1]
    exact chosen.2.2.2
  have targetMember := (commutes.membership_iff closed decoding permutation
    sourceDescriptor.2 descriptor maps typed).mp sourceMember
  refine ⟨((labelDerivative_entry ..).mp labelEdge).2.1, reservoir, ?_, ?_⟩
  · rw [slot]
    simp only [DescriptorPair, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨True.intro, descriptor⟩
  · rw [slot]
    exact targetMember

theorem chosenLabel_transport_iff {order : DefinableGlobalWellOrder V}
    {pool books decoder level graph images beta delta carrier X label target : V}
    (auto : Automorphism pool books level graph) (closed : ClosedPool order pool)
    (index : level ∈ pool) (ordinal : IsOrdinal level) (betaBelow : beta ∈ level)
    (deltaBelow : delta ∈ level) (proper : delta ≠ 0) (different : beta ≠ delta)
    (decoding : Decoding pool books beta carrier decoder) (permutation : Permutation carrier images)
    (commutes : DecodingMaps pool books beta decoder (derivative pool beta level graph) images)
    (typed : X ⊆ carrier)
    (labelEdge : (⟨label, target⟩ₖ : V) ∈ labelDerivative pool delta (derivative pool delta level graph)) :
    ChosenLabel pool books decoder beta delta X label ↔
      ChosenLabel pool books decoder beta delta (image images X) target := by
  constructor
  · exact fun chosen => chosen.transport auto closed index ordinal betaBelow deltaBelow proper different
      decoding permutation commutes typed labelEdge
  · intro chosen
    have backwardEdge : (⟨target, label⟩ₖ : V) ∈
        labelDerivative pool delta (derivative pool delta level (reverseGraph graph)) := by
      simpa only [derivative_reverse, labelDerivative, pathSlice_reverse] using reverseGraph_entry.mpr labelEdge
    have backwardCommutes : DecodingMaps pool books beta decoder
        (derivative pool beta level (reverseGraph graph)) (reverseGraph images) := by
      rw [derivative_reverse]
      exact commutes.reverse closed decoding permutation (auto.derivative closed index ordinal betaBelow).function
    have result := chosen.transport auto.reverse closed index ordinal betaBelow deltaBelow proper different
      decoding permutation.reverse backwardCommutes permutation.image_subset backwardEdge
    simpa only [permutation.image_reverse_image typed] using result

end OpenTuring.SetTheory.Supported
