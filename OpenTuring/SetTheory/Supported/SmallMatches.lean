module
public import OpenTuring.SetTheory.Supported.SmallDescriptors
public import OpenTuring.SetTheory.Supported.UncolouredExtension
public import OpenTuring.SetTheory.Supported.AtomExtension

/-! Ready-point images chosen inside a smaller closed pool.  Earlier
code membership, represented finite boundaries, and recovered coordinate
tuples provide all inputs to the actual fresh-code constructors. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Coding.FormulaWords

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem coloured_match_in_small {order : DefinableGlobalWellOrder V}
    {small pool books level graph source : V}
    (closed : ClosedPool order pool) (index : level ∈ pool)
    (smallClosed : ClosedPool order small) (smallIndex : level ∈ small) (included : small ⊆ pool)
    (codes : LowerCodesIn small books level) (iso : PartialIso pool books level graph)
    (verticesIn : vertexSet (range graph) ∈ small) (images : range graph ⊆ tokens small level)
    (coloured : Coloured pool books level source)
    (covered : coordinateChildren pool books level source ⊆ domain graph) :
    ∃ target ∈ small, PointMatch pool books level graph source target ∧ target ∉ range graph := by
  obtain ⟨_, nonempty, _, below, descriptor⟩ := coloured.parameters
  have sourceCoordinates := coloured.coordinates_typed closed index
  have sourceCovered : range (parentCoordinates pool source) ⊆ domain graph := coloured.children_eq ▸ covered
  obtain ⟨mappedType, maps, signature⟩ := iso.map_tuple sourceCoordinates sourceCovered
  let mapped := tupleMap graph (parentCoordinates pool source)
  let args := recoverTuple (pathTail (tokenPath source)) mapped
  have mappedSmall : TokenTuple small level mapped := (mem_tupleUniverse _ _).mpr
    ⟨mappedType.sequence, mappedType.length_natural, subset_trans maps.target_subset images⟩
  have gammaIn : colourSource source ∈ small :=
    smallClosed.transitive.transitive _ smallIndex _ coloured.source_below
  have argsSmall : TokenTuple small (colourSource source) args := recoveredTuple_small closed index smallClosed gammaIn
    descriptor.tuple coloured.1.path nonempty below mappedType mappedSmall signature
  have reservoirIn : (⟨colourSource source, pathMinimum (tokenPath source)⟩ₖ : V) ∈ small :=
    smallClosed.orderedPair gammaIn (coloured.minimum_in_small smallClosed smallIndex)
  have codeIn := descriptor.code_in_small smallClosed codes coloured.source_below
  obtain ⟨target, targetIn, image, _⟩ := label_image_exists_in smallClosed smallIndex included iso verticesIn
    coloured.1 coloured.2.1 reservoirIn (smallClosed.orderedPair codeIn (argsSmall.in_closedPool smallClosed))
    smallClosed.empty smallClosed.empty (fun _ member => (not_mem_empty member).elim)
    (fun _ _ _ _ member => not_mem_empty member)
  exact ⟨target, targetIn, coloured_point_match closed index coloured mappedType maps signature image, image.fresh⟩

theorem ready_match_in_small {order : DefinableGlobalWellOrder V}
    {small pool books level graph source : V}
    (closed : ClosedPool order pool) (index : level ∈ pool)
    (smallClosed : ClosedPool order small) (smallIndex : level ∈ small) (included : small ⊆ pool)
    (codes : LowerCodesIn small books level) (iso : PartialIso pool books level graph)
    (finite : InternallyFinite graph) (images : range graph ⊆ tokens small level)
    (sourceType : TokenAt pool level source)
    (covered : coordinateChildren pool books level source ⊆ domain graph) :
    ∃ target ∈ small, PointMatch pool books level graph source target ∧ target ∉ range graph := by
  have verticesIn := vertexSet_in_small smallClosed finite iso.function
    (fun token member => (mem_tokens small level token).mp (images token member))
  rcases sourceType.sort with atom | label
  · obtain ⟨target, targetIn, matched, fresh, _, _⟩ := atom_match_exists_in smallClosed smallIndex included iso
      verticesIn sourceType atom smallClosed.empty smallClosed.empty
      (fun _ member => (not_mem_empty member).elim) (fun _ _ _ _ member => not_mem_empty member)
    exact ⟨target, targetIn, matched, fresh⟩
  · by_cases coloured : Coloured pool books level source
    · exact coloured_match_in_small closed index smallClosed smallIndex included codes iso verticesIn images coloured covered
    · have zeroIn : (0 : V) ∈ small := by simpa only [zero_def] using smallClosed.empty
      obtain ⟨target, targetIn, image, _⟩ := label_image_exists_in smallClosed smallIndex included iso verticesIn
        sourceType label zeroIn zeroIn smallClosed.empty smallClosed.empty
        (fun _ member => (not_mem_empty member).elim) (fun _ _ _ _ member => not_mem_empty member)
      exact ⟨target, targetIn, uncoloured_point_match sourceType label coloured image, image.fresh⟩

end OpenTuring.SetTheory.Supported
