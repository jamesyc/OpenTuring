module
public import OpenTuring.SetTheory.Supported.RetainedExtensionality

/-! Every host subset of a lower type has a retained preobject extension.
If the distinguished code has odd depth, its actual immediate inverse has
even depth and the required alternate extension. Support is treated later. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Recursion.FiniteInverseChains

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem retained_extension_exists_preserving {order : DefinableGlobalWellOrder V}
    {pool types books decoders actions height level X : V}
    {P : V → Prop}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (heightOrdinal : IsOrdinal height)
    (codes : ∀ beta ∈ height, beta ≠ 0 → value books beta ⊆ pool)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (equivariance : ∀ beta ∈ height, beta ≠ 0 → ∀ graph ∈ automorphisms pool books beta,
      DecodingCommutes pool books beta (value decoders beta) graph (value (value actions beta) graph))
    (raw : ∀ beta ∈ height, beta ≠ 0 → ∀ graph ∈ automorphisms pool books beta,
      value (value (value actions beta) graph) 0 = atomDerivative pool beta graph)
    (below : level ∈ height) (typed : X ⊆ typeAt pool types level)
    (initial : P (preobjectCode level X))
    (backwards : ∀ original previous, Inverse pool types books decoders height original previous →
      P original → P previous) :
    ∃ object, Retained pool types books decoders height object ∧
      objectExtension pool books decoders object level = X ∧ P object := by
  by_cases empty : X = ∅
  · exact ⟨emptyPreobject, Retained.empty ..,
      (objectExtension_empty pool books decoders level).trans empty.symm,
      by simpa only [empty, preobjectCode_empty] using initial⟩
  let original := preobjectCode level X
  have formed : Preobject pool types height original := Preobject.code below typed
  have originalLevel : kpair.π₁ original = level := by simp only [original, preobjectCode_nonempty empty, kpair.π₁_kpair]
  have originalContents : kpair.π₂ original = X := preobjectCode_contents ..
  have functional : Functional (Inverse pool types books decoders height) :=
    inverse_functional closed heightIn codes decoding
  have terminating := inverse_terminates closed heightIn heightOrdinal decoding equivariance raw
  have defined := inverse_defined pool types books decoders height
  rcases even_or_odd (Inverse pool types books decoders height) original with even | odd
  · refine ⟨original, Retained.of_even formed (terminating original) even, ?_, initial⟩
    rw [← originalLevel, objectExtension_distinguished, originalContents]
  · have available : ∃ previous, Inverse pool types books decoders height original previous := by
      by_contra missing
      have terminal : ∀ previous, ¬Inverse pool types books decoders height original previous := by
        simpa only [not_exists] using missing
      exact (odd_iff_not_even _ original).mp odd (even_terminal defined functional terminal)
    obtain ⟨previous, step⟩ := available
    have previousEven := (odd_step_iff defined functional step (terminating previous)).mp odd
    refine ⟨previous, Retained.of_even step.target (terminating previous) previousEven, ?_,
      backwards original previous step initial⟩
    have proper : level ≠ 0 := originalLevel ▸ step.2.2.1
    have different : level ≠ kpair.π₁ previous := by
      intro same
      exact step.2.2.2.2.2.1 (same.symm.trans originalLevel.symm)
    rw [objectExtension_alternate different proper, ← originalLevel, ← step.specification, originalContents]

theorem retained_extension_exists {order : DefinableGlobalWellOrder V}
    {pool types books decoders actions height level X : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (heightOrdinal : IsOrdinal height)
    (codes : ∀ beta ∈ height, beta ≠ 0 → value books beta ⊆ pool)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (equivariance : ∀ beta ∈ height, beta ≠ 0 → ∀ graph ∈ automorphisms pool books beta,
      DecodingCommutes pool books beta (value decoders beta) graph (value (value actions beta) graph))
    (raw : ∀ beta ∈ height, beta ≠ 0 → ∀ graph ∈ automorphisms pool books beta,
      value (value (value actions beta) graph) 0 = atomDerivative pool beta graph)
    (below : level ∈ height) (typed : X ⊆ typeAt pool types level) :
    ∃ object, Retained pool types books decoders height object ∧
      objectExtension pool books decoders object level = X := by
  obtain ⟨object, retained, extension, _⟩ := retained_extension_exists_preserving (P := fun _ => True)
    closed heightIn heightOrdinal codes decoding equivariance raw below typed True.intro
    (fun _ _ _ _ => True.intro)
  exact ⟨object, retained, extension⟩

end OpenTuring.SetTheory.Supported
