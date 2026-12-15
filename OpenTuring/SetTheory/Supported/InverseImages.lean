module
public import OpenTuring.SetTheory.Supported.AlternateImages
public import OpenTuring.SetTheory.Supported.InverseRelation

/-! The represented preobject image preserves the actual partial inverse.
Compatibility of alternate images is derived from the labelled path
calculation and the earlier decoder/action invariants. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def AlternatesCompatible (pool types books decoders height maps : V) : Prop :=
  ∀ beta ∈ height, ∀ delta ∈ height, delta ≠ 0 → beta ≠ delta → ∀ X, X ⊆ typeAt pool types beta →
    image (value maps delta) (alternate pool books (value decoders beta) beta delta X) =
      alternate pool books (value decoders beta) beta delta (image (value maps beta) X)

theorem alternatesCompatible_of_actions {order : DefinableGlobalWellOrder V}
    {pool types books decoders height graph maps lower : V}
    (auto : Automorphism pool books height graph) (closed : ClosedPool order pool)
    (heightIn : height ∈ pool) (ordinal : IsOrdinal height)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (permutations : ∀ beta ∈ height, Permutation (typeAt pool types beta) (value maps beta))
    (commutes : ∀ beta ∈ height,
      DecodingMaps pool books beta (value decoders beta) (derivative pool beta height graph) (value maps beta))
    (raw : ∀ delta ∈ height, delta ≠ 0 →
      value (value lower delta) 0 = atomDerivative pool delta (derivative pool delta height graph))
    (literals : ∀ delta ∈ height, delta ≠ 0 → ∀ label ∈ Pool.labels pool,
      (⟨literal pool label, movePreobject (value lower delta) (literal pool label)⟩ₖ : V) ∈ value maps delta) :
    AlternatesCompatible pool types books decoders height maps := by
  intro beta betaIn delta deltaIn proper different X typed
  exact alternate_relationImage auto closed heightIn ordinal betaIn deltaIn proper different
    (decoding _ betaIn) (permutations _ betaIn) (commutes _ betaIn) typed (raw _ deltaIn proper)
    (IsFunction.of_mem (permutations _ deltaIn).function) (literals _ deltaIn proper)

theorem Inverse.move {pool types books decoders height maps current previous : V}
    (permutations : ∀ beta ∈ height, Permutation (typeAt pool types beta) (value maps beta))
    (compatible : AlternatesCompatible pool types books decoders height maps)
    (step : Inverse pool types books decoders height current previous) :
    Inverse pool types books decoders height (movePreobject maps current) (movePreobject maps previous) := by
  have sourceTyped := step.source.2.2 step.source_nonempty
  have targetTyped := step.target.2.2 step.target_nonempty
  have sourceLevel := movePreobject_level permutations step.source step.source_nonempty
  have targetLevel := movePreobject_level permutations step.target step.target_nonempty
  have sourcePopulated := ne_empty_iff_isNonempty.mpr
    (relationImage_nonempty (permutations _ sourceTyped.1).function sourceTyped.2
      (ne_empty_iff_isNonempty.mp step.source_nonempty))
  have targetPopulated := ne_empty_iff_isNonempty.mpr
    (relationImage_nonempty (permutations _ targetTyped.1).function targetTyped.2
      (ne_empty_iff_isNonempty.mp step.target_nonempty))
  refine ⟨step.source.move permutations, step.target.move permutations, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sourceLevel]
    exact step.2.2.1
  · simpa only [movePreobject_contents] using sourcePopulated
  · simpa only [movePreobject_contents] using targetPopulated
  · rw [sourceLevel, targetLevel]
    exact step.2.2.2.2.2.1
  · rw [sourceLevel, targetLevel, movePreobject_contents, movePreobject_contents, step.specification]
    exact compatible _ targetTyped.1 _ sourceTyped.1 step.2.2.1 step.2.2.2.2.2.1 _ targetTyped.2

theorem movePreobject_inverse {pool types height maps inverse object : V}
    (permutations : ∀ beta ∈ height, Permutation (typeAt pool types beta) (value maps beta))
    (reversed : ∀ beta ∈ height, value inverse beta = reverseGraph (value maps beta))
    (formed : Preobject pool types height object) : movePreobject inverse (movePreobject maps object) = object := by
  by_cases empty : kpair.π₂ object = ∅
  · rw [formed.contents_empty_iff.mp empty]
    simp only [movePreobject_empty]
  · have typed := formed.2.2 empty
    change preobjectCode (kpair.π₁ (movePreobject maps object))
      (image (value inverse (kpair.π₁ (movePreobject maps object))) (kpair.π₂ (movePreobject maps object))) = object
    rw [movePreobject_level permutations formed empty, movePreobject_contents, reversed _ typed.1,
      (permutations _ typed.1).image_reverse_image typed.2]
    exact formed.eq_code

theorem inverse_lower_permutations {pool types height maps inverse : V}
    (permutations : ∀ beta ∈ height, Permutation (typeAt pool types beta) (value maps beta))
    (reversed : ∀ beta ∈ height, value inverse beta = reverseGraph (value maps beta)) :
    ∀ beta ∈ height, Permutation (typeAt pool types beta) (value inverse beta) := by
  intro beta member
  rw [reversed _ member]
  exact (permutations _ member).reverse

theorem inverse_terminal_image {pool types books decoders height maps inverse object : V}
    (permutations : ∀ beta ∈ height, Permutation (typeAt pool types beta) (value maps beta))
    (reversed : ∀ beta ∈ height, value inverse beta = reverseGraph (value maps beta))
    (backward : AlternatesCompatible pool types books decoders height inverse)
    (formed : Preobject pool types height object)
    (terminal : ∀ previous, ¬Inverse pool types books decoders height object previous) :
    ∀ previous, ¬Inverse pool types books decoders height (movePreobject maps object) previous := by
  intro previous step
  have transported := step.move (inverse_lower_permutations permutations reversed) backward
  rw [movePreobject_inverse permutations reversed formed] at transported
  exact terminal _ transported

end OpenTuring.SetTheory.Supported
