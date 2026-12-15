module
public import OpenTuring.SetTheory.Supported.AlternateExtensions

/-! A nonempty alternate extension has two distinct literal members.
The labelled witnesses are constructed from actual descriptor slots. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem Descriptor.code_in_pool {order : DefinableGlobalWellOrder V}
    {pool books beta code tuple : V} (closed : ClosedPool order pool)
    (codes : beta ≠ 0 → value books beta ⊆ pool) (descriptor : Descriptor pool books beta code tuple) : code ∈ pool := by
  rcases descriptor.2 with raw | proper
  · have lengthIn := closed.natural descriptor.tuple.length_natural
    have indexIn := closed.transitive.transitive _ lengthIn _ raw.2.2
    exact raw.2.1.symm ▸ closed.orderedPair lengthIn indexIn
  · exact codes proper.1 code proper.2.1

theorem chosen_label_exists {order : DefinableGlobalWellOrder V}
    {pool books graph beta delta X object code tuple excluded : V}
    (closed : ClosedPool order pool) (betaIn : beta ∈ pool) (deltaIn : delta ∈ pool)
    (descriptor : Descriptor pool books beta code tuple) (codeIn : code ∈ pool)
    (entry : (⟨(⟨code, tuple⟩ₖ : V), object⟩ₖ : V) ∈ graph) (objectIn : object ∈ X)
    (excludedIn : excluded ∈ pool) :
    ∃ label, ChosenLabel pool books graph beta delta X label ∧
      (⟨Pool.slot label, object⟩ₖ : V) ∈ graph ∧ label ∉ excluded := by
  obtain ⟨label, labelIn, reservoir, slot, _, _, fresh⟩ := Pool.generic_label closed (subset_refl pool)
    (closed.orderedPair betaIn deltaIn) (closed.orderedPair codeIn (descriptor.tuple.in_closedPool closed))
    closed.empty closed.empty excludedIn (fun _ member => (not_mem_empty member).elim)
    (fun _ member => (not_mem_empty member).elim)
  have valid : DescriptorPair pool books beta (Pool.slot label) := by
    rw [slot]
    simp only [DescriptorPair, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨True.intro, descriptor⟩
  have actual : (⟨Pool.slot label, object⟩ₖ : V) ∈ graph := slot.symm ▸ entry
  exact ⟨label, ⟨labelIn, reservoir, valid, object, objectIn, actual⟩, actual, fresh⟩

theorem decoding_label_exists {order : DefinableGlobalWellOrder V}
    {pool books graph beta delta carrier X object excluded : V}
    (closed : ClosedPool order pool) (betaIn : beta ∈ pool) (deltaIn : delta ∈ pool)
    (codes : beta ≠ 0 → value books beta ⊆ pool) (decoder : Decoding pool books beta carrier graph)
    (typed : X ⊆ carrier) (objectIn : object ∈ X) (excludedIn : excluded ∈ pool) :
    ∃ label, ChosenLabel pool books graph beta delta X label ∧
      (⟨Pool.slot label, object⟩ₖ : V) ∈ graph ∧ label ∉ excluded := by
  obtain ⟨code, tuple, descriptor, entry⟩ := decoder.exists_descriptor (typed object objectIn)
  exact chosen_label_exists closed betaIn deltaIn descriptor (descriptor.code_in_pool closed codes) entry objectIn excludedIn

theorem alternate_nonempty {order : DefinableGlobalWellOrder V}
    {pool books graph beta delta carrier X : V}
    (closed : ClosedPool order pool) (betaIn : beta ∈ pool) (deltaIn : delta ∈ pool)
    (codes : beta ≠ 0 → value books beta ⊆ pool) (decoder : Decoding pool books beta carrier graph)
    (typed : X ⊆ carrier) (populated : IsNonempty X) :
    IsNonempty (alternate pool books graph beta delta X) := by
  obtain ⟨object, objectIn⟩ := populated
  obtain ⟨label, chosen, _, _⟩ := decoding_label_exists closed betaIn deltaIn codes decoder typed objectIn closed.empty
  exact ⟨literal pool label, mem_alternate.mpr ⟨label, chosen, rfl⟩⟩

theorem alternate_two_members {order : DefinableGlobalWellOrder V}
    {pool books graph beta delta carrier X : V}
    (closed : ClosedPool order pool) (betaIn : beta ∈ pool) (deltaIn : delta ∈ pool)
    (codes : beta ≠ 0 → value books beta ⊆ pool) (decoder : Decoding pool books beta carrier graph)
    (typed : X ⊆ carrier) (populated : IsNonempty X) :
    ∃ first ∈ alternate pool books graph beta delta X, ∃ second ∈ alternate pool books graph beta delta X,
      first ≠ second := by
  obtain ⟨object, objectIn⟩ := populated
  obtain ⟨first, chosenFirst, _, _⟩ := decoding_label_exists closed betaIn deltaIn codes decoder typed objectIn closed.empty
  obtain ⟨second, chosenSecond, _, different⟩ := decoding_label_exists closed betaIn deltaIn codes decoder typed objectIn
    (closed.singleton ((Pool.mem_labels pool first).mp chosenFirst.1).1)
  refine ⟨literal pool first, mem_alternate.mpr ⟨first, chosenFirst, rfl⟩,
    literal pool second, mem_alternate.mpr ⟨second, chosenSecond, rfl⟩, ?_⟩
  intro same
  have equal := literal_injective closed chosenFirst.1 chosenSecond.1 same
  exact different (mem_singleton_iff.mpr equal.symm)

end OpenTuring.SetTheory.Supported
