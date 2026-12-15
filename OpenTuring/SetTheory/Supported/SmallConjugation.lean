module
public import OpenTuring.SetTheory.Supported.SmallExtension
public import OpenTuring.SetTheory.Supported.AutomorphismOperations

/-! Small-pool conjugation is derived from the actual finite diagram
construction and back-and-forth.  The only lower-stage input is membership
of the previously constructed code sets in the smaller closed pool. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions
open OpenTuring.SetTheory.Coding.FormulaWords

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem small_pool_conjugation {order : DefinableGlobalWellOrder V}
    {small pool books level base requirements : V}
    (closed : ClosedPool order pool) (index : level ∈ pool)
    (smallClosed : ClosedPool order small) (smallIndex : level ∈ small) (included : small ⊆ pool)
    (codes : LowerCodesIn small books level)
    (baseClosed : ClosedTokens pool books level base) (baseFinite : InternallyFinite base)
    (baseSmall : base ⊆ tokens small level)
    (finite : InternallyFinite requirements) (typed : requirements ⊆ tokens pool level) :
    ∃ graph ∈ automorphisms pool books level, Fixes graph base ∧ image graph requirements ⊆ tokens small level := by
  have initialIso := PartialIso.identity closed index baseClosed
  have initialFinite := baseFinite.functionGraph (identity_mem_function base)
  have initialState : SmallState small pool books level (SetTheory.identity base) :=
    ⟨closed.finite initialFinite (initialIso.graph_subset_pool closed), initialIso, initialFinite,
      (Permutation.identity base).onto.symm ▸ baseSmall⟩
  obtain ⟨diagram, state, extension, covers⟩ := small_finite_extension closed index smallClosed smallIndex included codes
    initialState finite (fun token member => (mem_tokens pool level token).mp (typed token member))
  obtain ⟨graph, member, includes, _⟩ := automorphism_extension_exists closed index state.1 state.2.1
  let auto := (mem_automorphisms pool books level graph).mp member
  let _ := auto.function
  refine ⟨graph, member, ?_, ?_⟩
  · intro point pointIn
    exact includes _ (extension _ (kpair_mem_identity_iff.mpr ⟨pointIn, rfl⟩))
  · intro target member
    obtain ⟨source, sourceIn, edge⟩ := mem_relationImage.mp member
    obtain ⟨image, read⟩ := mem_domain_iff.mp (covers source sourceIn)
    have same : image = target := IsFunction.unique (includes _ read) edge
    exact same ▸ state.2.2.2 image (mem_range_of_kpair_mem read)

theorem small_pool_tuple_conjugation {order : DefinableGlobalWellOrder V}
    {small pool books level base tuple : V}
    (closed : ClosedPool order pool) (index : level ∈ pool)
    (smallClosed : ClosedPool order small) (smallIndex : level ∈ small) (included : small ⊆ pool)
    (codes : LowerCodesIn small books level)
    (baseClosed : ClosedTokens pool books level base) (baseFinite : InternallyFinite base)
    (baseSmall : base ⊆ tokens small level) (formed : TokenTuple pool level tuple) :
    ∃ graph ∈ automorphisms pool books level, Fixes graph base ∧
      TokenTuple small level (tupleMap graph tuple) ∧ MapsTuple graph tuple (tupleMap graph tuple) := by
  obtain ⟨graph, member, fixed, images⟩ := small_pool_conjugation closed index smallClosed smallIndex included codes
    baseClosed baseFinite baseSmall formed.range_finite formed.entries
  let auto := (mem_automorphisms pool books level graph).mp member
  obtain ⟨mapped, maps, _⟩ := auto.toPartialIso.map_tuple formed (auto.domain_eq.symm ▸ formed.entries)
  have inSmall : TokenTuple small level (tupleMap graph tuple) := (mem_tupleUniverse _ _).mpr
    ⟨mapped.sequence, mapped.length_natural, maps.image_eq auto.function ▸ images⟩
  exact ⟨graph, member, fixed, inSmall, maps⟩

end OpenTuring.SetTheory.Supported
