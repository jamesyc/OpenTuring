module
public import OpenTuring.SetTheory.Actions.Permutations

/-! Set geometry for fresh images under represented permutations. -/
@[expose] public section

namespace OpenTuring.SetTheory.Actions

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem Fixes.preimage {carrier graph base source target : V}
    (permutation : Permutation carrier graph) (fixed : Fixes graph base)
    (inside : target ∈ base) (entry : (⟨source, target⟩ₖ : V) ∈ graph) : source = target :=
  permutation.injective source target target entry (fixed target inside)

theorem Fixes.image_inter {carrier graph base source : V}
    (permutation : Permutation carrier graph) (fixed : Fixes graph base) :
    image graph source ∩ base = source ∩ base := by
  apply mem_ext_iff.mpr
  intro point
  constructor
  · intro member
    obtain ⟨imageIn, baseIn⟩ := mem_inter_iff.mp member
    obtain ⟨original, originalIn, edge⟩ := mem_relationImage.mp imageIn
    exact mem_inter_iff.mpr ⟨fixed.preimage permutation baseIn edge ▸ originalIn, baseIn⟩
  · intro member
    obtain ⟨sourceIn, baseIn⟩ := mem_inter_iff.mp member
    exact mem_inter_iff.mpr ⟨mem_relationImage.mpr ⟨point, sourceIn, fixed point baseIn⟩, baseIn⟩

theorem fresh_image_inter {carrier graph base source outside : V}
    (permutation : Permutation carrier graph) (fixed : Fixes graph base)
    (commonInside : source ∩ base ⊆ outside)
    (fresh : ∀ point ∈ source, point ∉ base → ∀ target, (⟨point, target⟩ₖ : V) ∈ graph → target ∉ outside) :
    image graph source ∩ outside = source ∩ base := by
  let _ := IsFunction.of_mem permutation.function
  apply mem_ext_iff.mpr
  intro point
  constructor
  · intro member
    obtain ⟨imageIn, outsideIn⟩ := mem_inter_iff.mp member
    obtain ⟨original, originalIn, edge⟩ := mem_relationImage.mp imageIn
    by_cases baseIn : original ∈ base
    · have same : original = point := IsFunction.unique (fixed original baseIn) edge
      exact mem_inter_iff.mpr ⟨same ▸ originalIn, same ▸ baseIn⟩
    · exact (fresh original originalIn baseIn point edge outsideIn).elim
  · intro member
    obtain ⟨sourceIn, baseIn⟩ := mem_inter_iff.mp member
    exact mem_inter_iff.mpr ⟨mem_relationImage.mpr ⟨point, sourceIn, fixed point baseIn⟩,
      commonInside point member⟩

end OpenTuring.SetTheory.Actions
