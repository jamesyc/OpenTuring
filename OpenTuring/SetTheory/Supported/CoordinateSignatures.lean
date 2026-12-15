module
public import OpenTuring.SetTheory.Supported.CoordinateRecovery
public import OpenTuring.SetTheory.Supported.Descriptors

/-! Moving coordinates while preserving their paths and sorts produces
an eligible lower descriptor.  Recovery works at every internal finite arity. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem recoverToken_typed {pool gamma alpha tail source target : V}
    (low : TokenAt pool gamma source) (high : TokenAt pool alpha target)
    (path : tokenPath target \ tail = tokenPath source)
    (atoms : Pool.IsAtom (tokenVertex source) ↔ Pool.IsAtom (tokenVertex target)) :
    TokenAt pool gamma (recoverToken tail target) := by
  simp only [TokenAt, recoverToken_vertex, recoverToken_path]
  refine ⟨rfl, high.vertex_in, path.symm ▸ low.path_in, path.symm ▸ low.path, high.sort, ?_⟩
  exact fun zero => atoms.mp (low.2.2.2.2.2 zero)

theorem recoverTuple_signature_spec {order : DefinableGlobalWellOrder V}
    {pool gamma alpha parent source target : V} (closed : ClosedPool order pool) (index : alpha ∈ pool)
    (formed : TokenTuple pool gamma source) (high : PathAt parent alpha)
    (nonempty : IsNonempty (pathTail parent)) (below : gamma ∈ pathMinimum (pathTail parent))
    (targetType : TokenTuple pool alpha target)
    (signature : SameSignature (coordinateTuple pool gamma (pathTail parent) source) target) :
    TokenTuple pool gamma (recoverTuple (pathTail parent) target) ∧
      SameSignature source (recoverTuple (pathTail parent) target) ∧
      lh (recoverTuple (pathTail parent) target) = lh target ∧
      ∀ i ∈ lh target, znth (recoverTuple (pathTail parent) target) i =
        recoverToken (pathTail parent) (znth target i) := by
  let coordinates := coordinateTuple pool gamma (pathTail parent) source
  obtain ⟨coordinateType, coordinateLength, coordinateReads⟩ :=
    coordinateTuple_spec closed index formed high nonempty below
  have length : lh source = lh target := coordinateLength.symm.trans signature.1
  have coordinateRead (i : V) (available : i ∈ lh source) :
      tokenPath (znth target i) \ pathTail parent = tokenPath (znth source i) ∧
      (Pool.IsAtom (tokenVertex (znth source i)) ↔ Pool.IsAtom (tokenVertex (znth target i))) := by
    have info := signature.2 i (coordinateLength.symm ▸ available)
    rw [coordinateReads i available, mergeToken_path, mergeToken_vertex] at info
    exact ⟨by rw [← info.1]; exact coordinate_path_recovers (formed.entry available).path high nonempty below, info.2⟩
  have recovers (i : V) (available : i ∈ lh source) :
      TokenAt pool gamma (recoverToken (pathTail parent) (znth target i)) :=
    recoverToken_typed (formed.entry available) (targetType.entry (length ▸ available))
      (coordinateRead i available).1 (coordinateRead i available).2
  have all : ∀ token ∈ range target, TokenAt pool gamma (recoverToken (pathTail parent) token) := by
    intro token member
    obtain ⟨i, edge⟩ := mem_range_iff.mp member
    have available := targetType.sequence.lt_lh_of_mem edge
    rw [← targetType.sequence.znth_eq_of_mem edge]
    exact recovers i (length.symm ▸ available)
  obtain ⟨recoveredType, recoveredLength, recoveredReads⟩ :=
    recoverTuple_spec targetType.sequence targetType.length_natural all
  refine ⟨recoveredType, ⟨length.trans recoveredLength.symm, ?_⟩, recoveredLength, recoveredReads⟩
  intro i available
  rw [recoveredReads i (length ▸ available), recoverToken_path, recoverToken_vertex]
  exact ⟨(coordinateRead i available).1.symm, (coordinateRead i available).2⟩

theorem recoverTuple_signature {order : DefinableGlobalWellOrder V}
    {pool gamma alpha parent source target : V} (closed : ClosedPool order pool) (index : alpha ∈ pool)
    (formed : TokenTuple pool gamma source) (high : PathAt parent alpha)
    (nonempty : IsNonempty (pathTail parent)) (below : gamma ∈ pathMinimum (pathTail parent))
    (targetType : TokenTuple pool alpha target)
    (signature : SameSignature (coordinateTuple pool gamma (pathTail parent) source) target) :
    TokenTuple pool gamma (recoverTuple (pathTail parent) target) ∧
      SameSignature source (recoverTuple (pathTail parent) target) := by
  have spec := recoverTuple_signature_spec closed index formed high nonempty below targetType signature
  exact ⟨spec.1, spec.2.1⟩

theorem mergeToken_recover {pool level tail token : V} (formed : TokenAt pool level token)
    (included : tail ⊆ tokenPath token) : mergeToken tail (recoverToken tail token) = token := by
  have paths : (tokenPath token \ tail) ∪ tail = tokenPath token := by
    apply mem_ext_iff.mpr
    intro x
    simp only [mem_union_iff, mem_sdiff_iff]
    constructor
    · exact fun member => member.elim And.left (included x)
    · intro member
      by_cases inTail : x ∈ tail
      · exact .inr inTail
      · exact .inl ⟨member, inTail⟩
  unfold mergeToken
  rw [recoverToken_vertex, recoverToken_path, paths]
  exact formed.1.symm

theorem coordinateTuple_recovered {order : DefinableGlobalWellOrder V}
    {pool gamma alpha parent source target : V} (closed : ClosedPool order pool) (index : alpha ∈ pool)
    (formed : TokenTuple pool gamma source) (high : PathAt parent alpha)
    (nonempty : IsNonempty (pathTail parent)) (below : gamma ∈ pathMinimum (pathTail parent))
    (targetType : TokenTuple pool alpha target)
    (signature : SameSignature (coordinateTuple pool gamma (pathTail parent) source) target) :
    coordinateTuple pool gamma (pathTail parent) (recoverTuple (pathTail parent) target) = target := by
  obtain ⟨_, originalLength, originalReads⟩ := coordinateTuple_spec closed index formed high nonempty below
  obtain ⟨recoveredType, _, recoveredLength, recoveredReads⟩ :=
    recoverTuple_signature_spec closed index formed high nonempty below targetType signature
  obtain ⟨mappedType, mappedLength, mappedReads⟩ :=
    coordinateTuple_spec closed index recoveredType high nonempty below
  apply mappedType.sequence.lh_ext targetType.sequence (mappedLength.trans recoveredLength)
  intro i x y atX atY
  have available := targetType.sequence.lt_lh_of_mem atY
  have coordinateIndex := signature.1.symm ▸ available
  have sourceIndex := originalLength ▸ coordinateIndex
  have pathEq := (signature.2 i coordinateIndex).1
  rw [originalReads i sourceIndex, mergeToken_path] at pathEq
  have includes : pathTail parent ⊆ tokenPath (znth target i) := by
    rw [← pathEq]
    exact fun z member => mem_union_iff.mpr (.inr member)
  rw [← mappedType.sequence.znth_eq_of_mem atX, ← targetType.sequence.znth_eq_of_mem atY,
    mappedReads i (recoveredLength.symm ▸ available), recoveredReads i available,
    mergeToken_recover (targetType.entry available) includes]

theorem Descriptor.recover_coordinates {order : DefinableGlobalWellOrder V}
    {pool books gamma alpha code parent source target : V} (closed : ClosedPool order pool)
    (index : alpha ∈ pool) (formed : Descriptor pool books gamma code source)
    (high : PathAt parent alpha) (nonempty : IsNonempty (pathTail parent))
    (below : gamma ∈ pathMinimum (pathTail parent)) (targetType : TokenTuple pool alpha target)
    (signature : SameSignature (coordinateTuple pool gamma (pathTail parent) source) target) :
    Descriptor pool books gamma code (recoverTuple (pathTail parent) target) := by
  obtain ⟨typed, same⟩ := recoverTuple_signature closed index formed.tuple high nonempty below targetType signature
  exact formed.replace_tuple typed same

end OpenTuring.SetTheory.Supported
