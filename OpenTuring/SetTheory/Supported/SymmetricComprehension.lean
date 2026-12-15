module
public import OpenTuring.SetTheory.Supported.SupportedObjects
public import OpenTuring.SetTheory.Actions.FixedImages

/-! Symmetric comprehension for arbitrary host subsets, using actual
retention and preservation of the supplied finite support under the inverse. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem supported_extension_exists {order : DefinableGlobalWellOrder V}
    {pool types books decoders actions height families level X support : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (heightOrdinal : IsOrdinal height)
    (codes : ∀ beta ∈ height, beta ≠ 0 → value books beta ⊆ pool)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (equivariance : ∀ beta ∈ height, beta ≠ 0 → ∀ graph ∈ automorphisms pool books beta,
      DecodingCommutes pool books beta (value decoders beta) graph (value (value actions beta) graph))
    (raw : ∀ beta ∈ height, beta ≠ 0 → ∀ graph ∈ automorphisms pool books beta,
      value (value (value actions beta) graph) 0 = atomDerivative pool beta graph)
    (permutations : ∀ graph ∈ automorphisms pool books height, ∀ beta ∈ height,
      Permutation (typeAt pool types beta) (value (value families graph) beta))
    (compatible : ∀ graph ∈ automorphisms pool books height,
      AlternatesCompatible pool types books decoders height (value families graph))
    (below : level ∈ height) (typed : X ⊆ typeAt pool types level)
    (finite : InternallyFinite support) (supportType : support ⊆ tokens pool height)
    (stable : ∀ graph ∈ automorphisms pool books height, Fixes graph support →
      image (value (value families graph) level) X = X) :
    ∃ object, SupportedObject pool types books decoders height families object ∧
      objectExtension pool books decoders object level = X ∧ ObjectSupport pool books height families object support := by
  obtain ⟨object, retained, extension, supported⟩ := retained_extension_exists_preserving
    (P := fun object => ObjectSupport pool books height families object support)
    closed heightIn heightOrdinal codes decoding equivariance raw below typed
    (objectSupport_distinguished stable)
    (fun _ _ step supplied => objectSupport_inverse closed heightIn codes decoding permutations compatible step supplied)
  exact ⟨object, ⟨retained, support, finite, supportType, supported⟩, extension, supported⟩

theorem stage_comprehension {order : DefinableGlobalWellOrder V}
    {outer pool types books decoders actions height families level X support : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (heightOrdinal : IsOrdinal height)
    (outerClosed : ClosedPool order outer) (poolInOuter : pool ∈ outer) (heightInOuter : height ∈ outer)
    (earlier : ∀ beta ∈ height, beta ≠ 0 → value types beta ∈ outer)
    (codes : ∀ beta ∈ height, beta ≠ 0 → value books beta ⊆ pool)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (equivariance : ∀ beta ∈ height, beta ≠ 0 → ∀ graph ∈ automorphisms pool books beta,
      DecodingCommutes pool books beta (value decoders beta) graph (value (value actions beta) graph))
    (raw : ∀ beta ∈ height, beta ≠ 0 → ∀ graph ∈ automorphisms pool books beta,
      value (value (value actions beta) graph) 0 = atomDerivative pool beta graph)
    (permutations : ∀ graph ∈ automorphisms pool books height, ∀ beta ∈ height,
      Permutation (typeAt pool types beta) (value (value families graph) beta))
    (compatible : ∀ graph ∈ automorphisms pool books height,
      AlternatesCompatible pool types books decoders height (value families graph))
    (below : level ∈ height) (typed : X ⊆ typeAt pool types level)
    (finite : InternallyFinite support) (supportType : support ⊆ tokens pool height)
    (stable : ∀ graph ∈ automorphisms pool books height, Fixes graph support →
      image (value (value families graph) level) X = X) :
    ∃ object ∈ stageObjects outer pool types books decoders height families,
      objectExtension pool books decoders object level = X ∧ ObjectSupport pool books height families object support := by
  obtain ⟨object, supported, extension, supplied⟩ := supported_extension_exists closed heightIn heightOrdinal
    codes decoding equivariance raw permutations compatible below typed finite supportType stable
  exact ⟨object, supported.in_stage outerClosed poolInOuter heightInOuter earlier, extension, supplied⟩

end OpenTuring.SetTheory.Supported
