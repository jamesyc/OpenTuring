module
public import OpenTuring.SetTheory.Supported.PartialIsomorphisms

/-! A partial path isomorphism maps every internally finite tuple in its
domain and preserves the tuple's path and sort signature. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Coding.FormulaWords

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem PartialIso.map_tuple {pool books level graph tuple : V} (iso : PartialIso pool books level graph)
    (typed : TokenTuple pool level tuple) (covered : range tuple ⊆ domain graph) :
    TokenTuple pool level (tupleMap graph tuple) ∧ MapsTuple graph tuple (tupleMap graph tuple) ∧
      SameSignature tuple (tupleMap graph tuple) := by
  let _ := iso.function
  have function : graph ∈ tokens pool level ^ domain graph :=
    mem_function_of_mem_function_of_subset (IsFunction.mem_function graph)
      (fun token member => (mem_tokens pool level token).mpr (iso.targetClosed.1 token member))
  have source : tuple ∈ tupleUniverse (domain graph) :=
    (mem_tupleUniverse _ _).mpr ⟨typed.sequence, typed.length_natural, covered⟩
  obtain ⟨targetType, _, length, reads⟩ := tupleMap_spec function source
  refine ⟨targetType, MapsTuple.map function source, length.symm, ?_⟩
  intro i available
  exact ⟨iso.paths (reads i available), iso.atoms (reads i available)⟩

end OpenTuring.SetTheory.Supported
