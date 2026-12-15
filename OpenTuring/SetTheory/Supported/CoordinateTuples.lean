module
public import OpenTuring.SetTheory.Supported.TokenTuples
public import OpenTuring.SetTheory.Supported.PathTails
public import OpenTuring.SetTheory.Graphs.FiniteTupleSurjection

/-! Coordinate tuples are obtained with the library's represented tuple
map.  Raising paths by a common tail preserves every token's vertex. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

def mergeTokenDef : SetTheorySemisentence 3 :=
  f“out tail token. out = !kpair.dfn (!kpair.π₁.dfn token) (!union.dfn (!kpair.π₂.dfn token) tail)”

def coordinateMapDef : SetTheorySemisentence 4 :=
  “out pool level tail. ∃ domain, !tokensDef domain pool level ∧
    !(parameterGraphDef mergeTokenDef) out domain tail”

def coordinateTupleDef : SetTheorySemisentence 5 :=
  “out pool level tail tuple. ∃ map, !coordinateMapDef map pool level tail ∧ !tupleMapDef out map tuple”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def mergeToken (tail token : V) : V :=
  ⟨tokenVertex token, tokenPath token ∪ tail⟩ₖ

theorem mergeToken_defines : ℒₛₑₜ-function₂[V] (mergeToken : V → V → V) via mergeTokenDef :=
  .mk fun v => by
    simp [mergeTokenDef, kpair.defined.iff, kpair.π₁.defined.iff, kpair.π₂.defined.iff, union.defined.iff,
      mergeToken, tokenVertex, tokenPath]

theorem mergeToken_defined : ℒₛₑₜ-function₂[V] (mergeToken : V → V → V) := mergeToken_defines.to_definable

@[simp] theorem mergeToken_vertex (tail token : V) : tokenVertex (mergeToken tail token) = tokenVertex token :=
  tokenVertex_pair ..

@[simp] theorem mergeToken_path (tail token : V) : tokenPath (mergeToken tail token) = tokenPath token ∪ tail :=
  tokenPath_pair ..

noncomputable def coordinateMap (pool level tail : V) : V :=
  parameterGraph mergeToken mergeToken_defined (tokens pool level) tail

theorem coordinateMap_defines : ℒₛₑₜ-function₃[V] (coordinateMap : V → V → V → V) via coordinateMapDef := by
  have graph := parameterGraph_defines (mergeToken_defines (V := V))
  exact .mk fun v => by
    simp [coordinateMapDef, tokensDef_defines.iff, graph.iff, coordinateMap]

theorem coordinateMap_defined : ℒₛₑₜ-function₃[V] (coordinateMap : V → V → V → V) :=
  coordinateMap_defines.to_definable

noncomputable def coordinateTuple (pool level tail tuple : V) : V :=
  tupleMap (coordinateMap pool level tail) tuple

theorem coordinateTuple_defines :
    ℒₛₑₜ-function₄[V] (coordinateTuple : V → V → V → V → V) via coordinateTupleDef :=
  .mk fun v => by simp [coordinateTupleDef, coordinateMap_defines.iff, tupleMap_defines.iff, coordinateTuple]

theorem coordinateTuple_defined : ℒₛₑₜ-function₄[V] (coordinateTuple : V → V → V → V → V) :=
  coordinateTuple_defines.to_definable

theorem mergeToken_typed {order : DefinableGlobalWellOrder V} {pool gamma alpha token parent : V}
    (closed : ClosedPool order pool) (index : alpha ∈ pool) (formed : TokenAt pool gamma token)
    (high : PathAt parent alpha) (nonempty : IsNonempty (pathTail parent))
    (below : gamma ∈ pathMinimum (pathTail parent)) :
    TokenAt pool alpha (mergeToken (pathTail parent) token) := by
  apply TokenAt.code closed index formed.vertex_in
    (coordinate_path formed.path high nonempty below) formed.sort
  intro zero
  have tail := high.tail nonempty
  have empty := tail.1.type_zero_iff.mp (tail.2.trans zero)
  obtain ⟨x, member⟩ := nonempty.nonempty
  exact (not_mem_empty (empty ▸ member)).elim

theorem coordinateMap_function {order : DefinableGlobalWellOrder V} {pool gamma alpha parent : V}
    (closed : ClosedPool order pool) (index : alpha ∈ pool) (high : PathAt parent alpha)
    (nonempty : IsNonempty (pathTail parent)) (below : gamma ∈ pathMinimum (pathTail parent)) :
    coordinateMap pool gamma (pathTail parent) ∈ tokens pool alpha ^ tokens pool gamma := by
  apply parameterGraph_function mergeToken mergeToken_defined
  intro token member
  exact (mem_tokens pool alpha _).mpr (mergeToken_typed closed index
    ((mem_tokens pool gamma token).mp member) high nonempty below)

theorem coordinateTuple_spec {order : DefinableGlobalWellOrder V} {pool gamma alpha parent tuple : V}
    (closed : ClosedPool order pool) (index : alpha ∈ pool) (formed : TokenTuple pool gamma tuple)
    (high : PathAt parent alpha) (nonempty : IsNonempty (pathTail parent))
    (below : gamma ∈ pathMinimum (pathTail parent)) :
    TokenTuple pool alpha (coordinateTuple pool gamma (pathTail parent) tuple) ∧
      lh (coordinateTuple pool gamma (pathTail parent) tuple) = lh tuple ∧
      ∀ i ∈ lh tuple, znth (coordinateTuple pool gamma (pathTail parent) tuple) i =
        mergeToken (pathTail parent) (znth tuple i) := by
  obtain ⟨typed, _, length, edges⟩ := tupleMap_spec
    (coordinateMap_function closed index high nonempty below) formed
  refine ⟨typed, length, fun i member => ?_⟩
  exact ((parameterGraph_apply mergeToken mergeToken_defined (tokens pool gamma)
    (pathTail parent) (znth tuple i) _).mp (edges i member)).2

end OpenTuring.SetTheory.Supported
