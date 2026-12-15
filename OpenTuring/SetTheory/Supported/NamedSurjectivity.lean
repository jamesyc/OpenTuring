module
public import OpenTuring.SetTheory.Supported.NamedDecoder

/-! Every supported object has a descriptor: move one finite support
into the small pool, name the transported object, and read that name on
the inverse tuple image. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions
open OpenTuring.SetTheory.Coding.FormulaWords

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem namedDecoder_exists_descriptor {order : DefinableGlobalWellOrder V}
    {next small pool types books decoders height families objects object : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool)
    (smallClosed : ClosedPool order small) (smallIndex : height ∈ small) (included : small ⊆ pool)
    (nextClosed : ClosedPool order next) (smallIn : small ∈ next)
    (levelBound : ∀ object ∈ objects, kpair.π₁ object ∈ next)
    (codes : LowerCodesIn small books height)
    (action : GroupAction (tokens pool height) (automorphisms pool books height)
      (fun object => object ∈ objects) (preobjectAct families))
    (supported : SupportedObject pool types books decoders height families object)
    (objectIn : object ∈ objects) :
    ∃ code tuple, (⟨code, tuple⟩ₖ : V) ∈
      nameDomain pool height (names next small pool books decoders height families objects) ∧
      (⟨(⟨code, tuple⟩ₖ : V), object⟩ₖ : V) ∈
        namedDecoder next small pool books decoders height families objects := by
  obtain ⟨_, support, finite, typed, fixes⟩ := supported
  have emptyClosed : ClosedTokens pool books height (∅ : V) :=
    ⟨fun _ member => (not_mem_empty member).elim, fun _ member => (not_mem_empty member).elim⟩
  obtain ⟨graph, graphIn, _, imageSmall⟩ := small_pool_conjugation closed heightIn smallClosed smallIndex included codes
    emptyClosed InternallyFinite.empty (empty_subset _) finite typed
  have auto := (mem_automorphisms ..).mp graphIn
  have group := automorphism_family closed heightIn books
  have imageFinite := auto.image_finite finite (fun token member => (mem_tokens ..).mp (typed token member))
  obtain ⟨anchor, smallType, rangeEq⟩ := TokenTuple.enumeration imageFinite imageSmall
  have anchorFull : TokenTuple pool height anchor := (mem_tupleUniverse _ _).mpr
    ⟨smallType.sequence, smallType.length_natural, subset_trans smallType.entries (tokens_mono included)⟩
  have movedIn := action.preserves graph graphIn object objectIn
  have movedSupport := action.transport_support group objectIn fixes typed graphIn
  have named : Name small pool books decoders height families objects (preobjectAct families graph object)
      (⟨anchor, pattern small pool books decoders (preobjectAct families graph object)⟩ₖ : V) :=
    Name.pair movedIn smallType (rangeEq.symm ▸ movedSupport)
  have codeIn := named.in_names smallClosed nextClosed smallIn (levelBound _ movedIn)
  obtain ⟨targetType, maps, signature⟩ := auto.reverse.toPartialIso.map_tuple anchorFull
    (auto.reverse.domain_eq.symm ▸ anchorFull.entries)
  let code : V := ⟨anchor, pattern small pool books decoders (preobjectAct families graph object)⟩ₖ
  have domainIn : (⟨code, tupleMap (reverseGraph graph) anchor⟩ₖ : V) ∈
      nameDomain pool height (names next small pool books decoders height families objects) :=
    (nameDomain_reads closed).mpr ⟨codeIn, targetType, by simpa only [code, kpair.π₁_kpair] using signature⟩
  refine ⟨code, tupleMap (reverseGraph graph) anchor, domainIn, namedDecoder_entry.mpr ⟨domainIn, objectIn, ?_⟩⟩
  refine ⟨preobjectAct families graph object, ?_, ?_⟩
  · simpa only [kpair.π₁_kpair] using named
  · apply Or.inl
    refine ⟨reverseGraph graph, group.reverse_mem graph graphIn, ?_, ?_⟩
    · simpa only [code, kpair.π₁_kpair, kpair.π₂_kpair] using maps
    · exact (action.reverse_apply group graphIn objectIn).symm

theorem namedDecoder_onto {order : DefinableGlobalWellOrder V}
    {next small pool types books decoders height families objects : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool)
    (smallClosed : ClosedPool order small) (smallIndex : height ∈ small) (included : small ⊆ pool)
    (nextClosed : ClosedPool order next) (smallIn : small ∈ next)
    (levelBound : ∀ object ∈ objects, kpair.π₁ object ∈ next)
    (codes : LowerCodesIn small books height)
    (action : GroupAction (tokens pool height) (automorphisms pool books height)
      (fun object => object ∈ objects) (preobjectAct families))
    (supported : ∀ object ∈ objects, SupportedObject pool types books decoders height families object) :
    range (namedDecoder next small pool books decoders height families objects) = objects := by
  apply mem_ext_iff.mpr
  intro object
  constructor
  · intro member
    obtain ⟨pair, entry⟩ := mem_range_iff.mp member
    exact (namedDecoder_entry.mp entry).2.1
  · intro objectIn
    obtain ⟨code, tuple, _, entry⟩ := namedDecoder_exists_descriptor closed heightIn smallClosed smallIndex included
      nextClosed smallIn levelBound codes action (supported object objectIn) objectIn
    exact mem_range_iff.mpr ⟨⟨code, tuple⟩ₖ, entry⟩

end OpenTuring.SetTheory.Supported
