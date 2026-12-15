module
public import OpenTuring.SetTheory.Supported.SmallConjugation
public import OpenTuring.SetTheory.Supported.SingletonCoordinates

/-! A lower descriptor tuple can be moved into the small pool by a top
automorphism fixing a prescribed closed finite base. The resulting lower
map is the actual derivative, read coordinate by coordinate. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions
open OpenTuring.SetTheory.Coding.FormulaWords

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem small_pool_lower_tuple_conjugation {order : DefinableGlobalWellOrder V}
    {small pool books height base beta tuple : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (ordinal : IsOrdinal height)
    (smallClosed : ClosedPool order small) (smallIndex : height ∈ small) (included : small ⊆ pool)
    (codes : LowerCodesIn small books height)
    (baseClosed : ClosedTokens pool books height base) (baseFinite : InternallyFinite base)
    (baseSmall : base ⊆ tokens small height) (below : beta ∈ height) (formed : TokenTuple pool beta tuple) :
    ∃ graph ∈ automorphisms pool books height, Fixes graph base ∧
      ∃ mapped, TokenTuple small beta mapped ∧ TokenTuple pool beta mapped ∧
        SameSignature tuple mapped ∧ MapsTuple (derivative pool beta height graph) tuple mapped := by
  obtain ⟨raisedType, raisedLength, raisedReads⟩ :=
    coordinateTuple_singleton_spec closed heightIn ordinal below formed
  obtain ⟨graph, graphIn, fixed, upperSmall, upperMaps⟩ :=
    small_pool_tuple_conjugation closed heightIn smallClosed smallIndex included codes
      baseClosed baseFinite baseSmall raisedType
  have auto := (mem_automorphisms ..).mp graphIn
  have lowerAuto := auto.derivative closed heightIn ordinal below
  obtain ⟨lowerType, lowerMaps, signature⟩ := lowerAuto.toPartialIso.map_tuple formed
    (lowerAuto.domain_eq.symm ▸ formed.entries)
  refine ⟨graph, graphIn, fixed, _, ?_, lowerType, signature, lowerMaps⟩
  apply TokenTuple.of_entries lowerType.sequence lowerType.length_natural
  intro i available
  have sourceIndex := lowerMaps.2.2.1.symm ▸ available
  have raisedIndex := raisedLength.symm ▸ sourceIndex
  have upperIndex := upperMaps.2.2.1 ▸ raisedIndex
  have lowerEdge := lowerMaps.2.2.2 i sourceIndex
  have raisedEdge := ((derivative_entry ..).mp lowerEdge).2.2
  have upperEdge := upperMaps.2.2.2 i raisedIndex
  rw [raisedReads i sourceIndex] at upperEdge
  let _ := auto.function
  have same := IsFunction.unique raisedEdge upperEdge
  have vertices := congrArg tokenVertex same
  simp only [raiseToken_vertex] at vertices
  exact (lowerType.entry available).restrict smallClosed
    (smallClosed.transitive.transitive _ smallIndex _ below)
    (vertices.symm ▸ (upperSmall.entry upperIndex).vertex_in)

theorem small_pool_descriptor_conjugation {order : DefinableGlobalWellOrder V}
    {small pool books height base beta code tuple : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (ordinal : IsOrdinal height)
    (smallClosed : ClosedPool order small) (smallIndex : height ∈ small) (included : small ⊆ pool)
    (codes : LowerCodesIn small books height)
    (baseClosed : ClosedTokens pool books height base) (baseFinite : InternallyFinite base)
    (baseSmall : base ⊆ tokens small height) (below : beta ∈ height)
    (formed : Descriptor pool books beta code tuple) :
    ∃ graph ∈ automorphisms pool books height, Fixes graph base ∧
      ∃ mapped ∈ small, Descriptor pool books beta code mapped ∧
        MapsTuple (derivative pool beta height graph) tuple mapped := by
  obtain ⟨graph, graphIn, fixed, mapped, smallType, targetType, signature, maps⟩ :=
    small_pool_lower_tuple_conjugation closed heightIn ordinal smallClosed smallIndex included codes
      baseClosed baseFinite baseSmall below formed.tuple
  exact ⟨graph, graphIn, fixed, mapped, smallType.in_closedPool smallClosed,
    formed.replace_tuple targetType signature, maps⟩

end OpenTuring.SetTheory.Supported
