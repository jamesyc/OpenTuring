module
public import OpenTuring.SetTheory.Supported.CoordinateTuples

/-! Coordinates recover their lower paths by deleting the common
tail.  Recovery is an actual internal tuple map with fixed source syntax. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Coding.FormulaWords

def recoverTokenDef : SetTheorySemisentence 3 :=
  f“out tail token. out = !kpair.dfn (!kpair.π₁.dfn token) (!sdiff.dfn (!kpair.π₂.dfn token) tail)”

def recoverTupleDef : SetTheorySemisentence 3 :=
  f“out tail tuple. out = !tupleMapDef
    (!(parameterGraphDef recoverTokenDef) (!range.dfn tuple) tail) tuple”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def recoverToken (tail token : V) : V := ⟨tokenVertex token, tokenPath token \ tail⟩ₖ

theorem recoverToken_defines : ℒₛₑₜ-function₂[V] (recoverToken : V → V → V) via recoverTokenDef :=
  .mk fun v => by
    simp [recoverTokenDef, kpair.defined.iff, kpair.π₁.defined.iff, kpair.π₂.defined.iff,
      sdiff.defined.iff, recoverToken, tokenVertex, tokenPath]

theorem recoverToken_defined : ℒₛₑₜ-function₂[V] (recoverToken : V → V → V) := recoverToken_defines.to_definable

@[simp] theorem recoverToken_vertex (tail token : V) : tokenVertex (recoverToken tail token) = tokenVertex token :=
  tokenVertex_pair ..

@[simp] theorem recoverToken_path (tail token : V) : tokenPath (recoverToken tail token) = tokenPath token \ tail :=
  tokenPath_pair ..

theorem recoverToken_merge {pool gamma alpha parent source : V}
    (typed : TokenAt pool gamma source) (high : PathAt parent alpha)
    (nonempty : IsNonempty (pathTail parent)) (below : gamma ∈ pathMinimum (pathTail parent)) :
    recoverToken (pathTail parent) (mergeToken (pathTail parent) source) = source := by
  unfold recoverToken
  rw [mergeToken_vertex, mergeToken_path,
    coordinate_path_recovers typed.path high nonempty below]
  exact typed.1.symm

theorem mergeToken_injective {pool gamma alpha parent first second : V}
    (one : TokenAt pool gamma first) (two : TokenAt pool gamma second) (high : PathAt parent alpha)
    (nonempty : IsNonempty (pathTail parent)) (below : gamma ∈ pathMinimum (pathTail parent))
    (same : mergeToken (pathTail parent) first = mergeToken (pathTail parent) second) : first = second := by
  have recovered := congrArg (recoverToken (pathTail parent)) same
  rwa [recoverToken_merge one high nonempty below, recoverToken_merge two high nonempty below] at recovered

noncomputable def recoverTuple (tail tuple : V) : V :=
  tupleMap (parameterGraph recoverToken recoverToken_defined (range tuple) tail) tuple

theorem recoverTuple_defines : ℒₛₑₜ-function₂[V] (recoverTuple : V → V → V) via recoverTupleDef := by
  have graph := parameterGraph_defines (recoverToken_defines (V := V))
  exact .mk fun v => by
    simp [recoverTupleDef, tupleMap_defines.iff, graph.iff, range.defined.iff, recoverTuple]

theorem recoverTuple_defined : ℒₛₑₜ-function₂[V] (recoverTuple : V → V → V) := recoverTuple_defines.to_definable

theorem recoverTuple_spec {pool level tail tuple : V} (sequence : Seq tuple) (finite : lh tuple ∈ (ω : V))
    (typed : ∀ token ∈ range tuple, TokenAt pool level (recoverToken tail token)) :
    TokenTuple pool level (recoverTuple tail tuple) ∧ lh (recoverTuple tail tuple) = lh tuple ∧
      ∀ i ∈ lh tuple, znth (recoverTuple tail tuple) i = recoverToken tail (znth tuple i) := by
  have function := parameterGraph_function recoverToken recoverToken_defined (range tuple) (tokens pool level) tail
    (fun token member => (mem_tokens pool level _).mpr (typed token member))
  have source : tuple ∈ tupleUniverse (range tuple) :=
    (mem_tupleUniverse _ _).mpr ⟨sequence, finite, subset_refl _⟩
  obtain ⟨target, _, length, reads⟩ := tupleMap_spec function source
  refine ⟨target, length, ?_⟩
  intro i member
  exact ((parameterGraph_apply recoverToken recoverToken_defined (range tuple) tail _ _).mp (reads i member)).2

theorem recoverTuple_coordinates {order : DefinableGlobalWellOrder V}
    {pool gamma alpha parent tuple : V} (closed : ClosedPool order pool) (index : alpha ∈ pool)
    (formed : TokenTuple pool gamma tuple) (high : PathAt parent alpha)
    (nonempty : IsNonempty (pathTail parent)) (below : gamma ∈ pathMinimum (pathTail parent)) :
    recoverTuple (pathTail parent) (coordinateTuple pool gamma (pathTail parent) tuple) = tuple := by
  let coordinates := coordinateTuple pool gamma (pathTail parent) tuple
  obtain ⟨coordinateType, coordinateLength, coordinateReads⟩ :=
    coordinateTuple_spec closed index formed high nonempty below
  have recovers (i : V) (member : i ∈ lh tuple) :
      recoverToken (pathTail parent) (znth coordinates i) = znth tuple i := by
    rw [coordinateReads i member]
    exact recoverToken_merge (formed.entry member) high nonempty below
  have typed : ∀ token ∈ range coordinates, TokenAt pool gamma (recoverToken (pathTail parent) token) := by
    intro token member
    obtain ⟨i, edge⟩ := mem_range_iff.mp member
    have available : i ∈ lh tuple := coordinateLength ▸ coordinateType.sequence.lt_lh_of_mem edge
    rw [← coordinateType.sequence.znth_eq_of_mem edge, recovers i available]
    exact formed.entry available
  obtain ⟨recoveredType, length, reads⟩ :=
    recoverTuple_spec coordinateType.sequence coordinateType.length_natural typed
  apply recoveredType.sequence.lh_ext formed.sequence (length.trans coordinateLength)
  intro i x y atX atY
  have available := formed.sequence.lt_lh_of_mem atY
  rw [← recoveredType.sequence.znth_eq_of_mem atX, ← formed.sequence.znth_eq_of_mem atY,
    reads i (coordinateLength.symm ▸ available), recovers i available]

end OpenTuring.SetTheory.Supported
