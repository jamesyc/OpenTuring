module
public import OpenTuring.SetTheory.Supported.DerivativeOperations
public import OpenTuring.SetTheory.Supported.RawDerivatives

/-! A one-level coordinate lift is exactly the represented raising map.
The formulas also apply to the raw source level. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem mergeToken_singleton (level token : V) : mergeToken ({level} : V) token = raiseToken token level := by
  simp only [mergeToken, raiseToken]
  apply congrArg (kpair (tokenVertex token))
  apply mem_ext_iff.mpr
  intro x
  simp only [mem_union_iff, mem_singleton_iff, mem_insert]
  exact or_comm

theorem coordinateTuple_singleton_spec {order : DefinableGlobalWellOrder V}
    {pool old level tuple : V} (closed : ClosedPool order pool) (index : level ∈ pool)
    (ordinal : IsOrdinal level) (above : old ∈ level) (formed : TokenTuple pool old tuple) :
    TokenTuple pool level (coordinateTuple pool old ({level} : V) tuple) ∧
      lh (coordinateTuple pool old ({level} : V) tuple) = lh tuple ∧
      ∀ i ∈ lh tuple, znth (coordinateTuple pool old ({level} : V) tuple) i = raiseToken (znth tuple i) level := by
  have function : coordinateMap pool old ({level} : V) ∈ tokens pool level ^ tokens pool old := by
    apply parameterGraph_function
    intro token member
    rw [mergeToken_singleton]
    exact (mem_tokens ..).mpr (raiseToken_typed closed ((mem_tokens ..).mp member) ordinal above index)
  obtain ⟨typed, _, length, reads⟩ := tupleMap_spec function formed
  refine ⟨typed, length, ?_⟩
  intro i member
  have edge := reads i member
  have actual := ((parameterGraph_apply mergeToken mergeToken_defined (tokens pool old)
    ({level} : V) (znth tuple i) _).mp edge).2
  exact actual.trans (mergeToken_singleton level (znth tuple i))

theorem raisedSingleton_minimum {old level : V} (oldOrdinal : IsOrdinal old) (proper : old ≠ 0)
    (ordinal : IsOrdinal level) (above : old ∈ level) : pathMinimum (insert level ({old} : V)) = old := by
  simpa only [pathMinimum, sInter_singleton] using
    (PathAt.singleton oldOrdinal proper).minimum_raise proper ordinal above

theorem raisedSingleton_tail {old level : V} (oldOrdinal : IsOrdinal old) (proper : old ≠ 0)
    (ordinal : IsOrdinal level) (above : old ∈ level) : pathTail (insert level ({old} : V)) = ({level} : V) := by
  rw [(PathAt.singleton oldOrdinal proper).tail_raise proper ordinal above]
  have tailEmpty : pathTail ({old} : V) = ∅ := by
    apply mem_ext_iff.mpr
    intro x
    simp [mem_pathTail, pathMinimum]
  rw [tailEmpty]
  apply mem_ext_iff.mpr
  intro x
  simp [mem_insert]

end OpenTuring.SetTheory.Supported
