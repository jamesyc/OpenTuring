module
public import OpenTuring.SetTheory.Supported.SupportCopies

/-! The separated fresh configuration permits the required union of a
restricted automorphism with an identity map.  Back-and-forth extends
that actual finite closed diagram. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem SupportCopies.amalgamate {order : DefinableGlobalWellOrder V}
    {pool books level A B graph first second : V} (closed : ClosedPool order pool) (index : level ∈ pool)
    (copies : SupportCopies pool books level A B graph first second)
    (aClosed : ClosedTokens pool books level A) (bClosed : ClosedTokens pool books level B)
    (aFinite : InternallyFinite A) (bFinite : InternallyFinite B)
    (auto : Automorphism pool books level graph) (fixed : Fixes graph (A ∩ B)) :
    ∃ extension ∈ automorphisms pool books level, Fixes extension (image second B) ∧
      ∀ point ∈ A, ∀ target, (⟨point, target⟩ₖ : V) ∈ graph → (⟨point, target⟩ₖ : V) ∈ extension := by
  let _ := auto.function
  let E := image second B
  have eClosed : ClosedTokens pool books level E := copies.second_auto.image_closed bClosed
  have eFinite : InternallyFinite E := copies.second_auto.image_finite bFinite bClosed.1
  have common_of_overlap : ∀ point ∈ E, point ∈ A ∪ image graph A → point ∈ A ∩ B :=
    fun point eMember zMember => copies.overlap ▸ mem_inter_iff.mpr ⟨eMember, zMember⟩
  have overlap : ∀ point ∈ A, point ∈ E → (⟨point, point⟩ₖ : V) ∈ graph :=
    fun point aMember eMember => fixed point (common_of_overlap point eMember (mem_union_iff.mpr (.inl aMember)))
  have imageOverlap : ∀ point ∈ A, ∀ target ∈ E, (⟨point, target⟩ₖ : V) ∈ graph → point = target := by
    intro point pointIn target targetIn edge
    have common := common_of_overlap target targetIn (mem_union_iff.mpr
      (.inr (mem_relationImage.mpr ⟨point, pointIn, edge⟩)))
    exact fixed.preimage auto.permutation common edge
  have cross : ∀ point ∈ A, ∀ target, (⟨point, target⟩ₖ : V) ∈ graph → ∀ other ∈ E,
      (TokenIncidence point other ↔ TokenIncidence target other) ∧
      (TokenIncidence other point ↔ TokenIncidence other target) := by
    intro point pointIn target edge other otherIn
    by_cases otherCommon : other ∈ A ∩ B
    · exact ⟨auto.incidence point other target other edge (fixed other otherCommon),
        auto.incidence other point other target (fixed other otherCommon) edge⟩
    by_cases pointCommon : point ∈ A ∩ B
    · have same : point = target := IsFunction.unique (fixed point pointCommon) edge
      exact same ▸ ⟨Iff.rfl, Iff.rfl⟩
    have targetNew : target ∉ A ∩ B := by
      intro member
      exact pointCommon ((fixed.preimage auto.permutation member edge).symm ▸ member)
    have before := copies.separated other otherIn otherCommon point
      (mem_union_iff.mpr (.inl pointIn)) pointCommon
    have after := copies.separated other otherIn otherCommon target
      (mem_union_iff.mpr (.inr (mem_relationImage.mpr ⟨point, pointIn, edge⟩))) targetNew
    exact ⟨iff_of_false before.2 after.2, iff_of_false before.1 after.1⟩
  let diagram := SetTheory.restrict graph A ∪ SetTheory.identity E
  have diagramIso : PartialIso pool books level diagram := auto.adjoin_identity closed index aClosed eClosed
    overlap imageOverlap (fun p hp t edge other otherIn => (cross p hp t edge other otherIn).1)
      (fun p hp t edge other otherIn => (cross p hp t edge other otherIn).2)
  have diagramFinite : InternallyFinite diagram :=
    (aFinite.functionGraph (restrict_function auto.function_on
      (fun token member => (mem_tokens pool level token).mpr (aClosed.1 token member)))).union
      (eFinite.functionGraph (identity_mem_function E))
  have diagramIn : diagram ∈ pool := closed.finite diagramFinite (diagramIso.graph_subset_pool closed)
  obtain ⟨extension, member, includes, _⟩ := automorphism_extension_exists closed index diagramIn diagramIso
  refine ⟨extension, member, ?_, ?_⟩
  · intro point pointIn
    exact includes _ (mem_union_iff.mpr (.inr (kpair_mem_identity_iff.mpr ⟨pointIn, rfl⟩)))
  · intro point pointIn target edge
    exact includes _ (mem_union_iff.mpr (.inl (kpair_mem_restrict_iff.mpr ⟨edge, pointIn⟩)))

end OpenTuring.SetTheory.Supported
