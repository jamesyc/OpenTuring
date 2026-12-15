module
public import OpenTuring.SetTheory.Supported.LabelImages
public import OpenTuring.SetTheory.Supported.ParentSlots
public import OpenTuring.SetTheory.Supported.MappedTuples
public import OpenTuring.SetTheory.Supported.CoordinateSignatures

/-! The image of a coloured label is constructed from the images of its
already mapped coordinates.  Tail recovery supplies an actual eligible
lower descriptor and remerging reconstructs the entire coordinate tuple. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem coloured_point_match {order : DefinableGlobalWellOrder V}
    {pool books level graph source excluded target mapped : V}
    (closed : ClosedPool order pool) (index : level ∈ pool)
    (coloured : Coloured pool books level source) (mappedType : TokenTuple pool level mapped)
    (maps : MapsTuple graph (parentCoordinates pool source) mapped)
    (signature : SameSignature (parentCoordinates pool source) mapped)
    (image : LabelImage pool level graph source
      (⟨colourSource source, pathMinimum (tokenPath source)⟩ₖ : V)
      (⟨colourCode source, recoverTuple (pathTail (tokenPath source)) mapped⟩ₖ : V) excluded target) :
    PointMatch pool books level graph source target := by
  obtain ⟨data, nonempty, different, below, descriptor⟩ := coloured.parameters
  let args := recoverTuple (pathTail (tokenPath source)) mapped
  have newDescriptor : Descriptor pool books (colourSource source) (colourCode source) args :=
    descriptor.recover_coordinates closed index coloured.1.path nonempty below mappedType signature
  have targetData : ParentData target (colourSource source) (pathMinimum (tokenPath source))
      (colourCode source) args (pathTail (tokenPath source)) :=
    ⟨by rw [image.path], by rw [image.path], image.reservoir_eq, image.slot_eq⟩
  have targetColoured : Coloured pool books level target :=
    ⟨image.type, image.label, colourSource source, pathMinimum (tokenPath source), colourCode source,
      args, pathTail (tokenPath source), targetData, nonempty, different, below, newDescriptor⟩
  have canonical := targetData.canonical
  have recomputed : parentCoordinates pool target = mapped := by
    unfold parentCoordinates
    rw [← canonical.1, ← canonical.2.2.2.1, ← canonical.2.2.2.2]
    exact coordinateTuple_recovered closed index descriptor.tuple coloured.1.path nonempty below mappedType signature
  refine ⟨coloured.1, image.type, image.path.symm,
    iff_of_false (fun atom => Pool.atom_not_label atom coloured.2.1)
      (fun atom => Pool.atom_not_label atom image.label),
    iff_of_true coloured targetColoured,
    fun _ => ⟨canonical.1, canonical.2.2.1, recomputed.symm ▸ maps⟩, ?_, image.incidence⟩
  intro old targetOld _
  exact iff_of_false (fun edge => Pool.atom_not_label edge.2.1 coloured.2.1)
    (fun edge => Pool.atom_not_label edge.2.1 image.label)

theorem coloured_match_exists_avoiding {order : DefinableGlobalWellOrder V} {pool books level graph source excluded forbidden : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (graphIn : graph ∈ pool)
    (iso : PartialIso pool books level graph) (coloured : Coloured pool books level source)
    (covered : coordinateChildren pool books level source ⊆ domain graph) (excludedIn : excluded ∈ pool)
    (forbiddenIn : forbidden ∈ pool) (forbiddenAtoms : ∀ vertex ∈ forbidden, Pool.IsAtom vertex)
    (compatible : ∀ old image, (⟨old, image⟩ₖ : V) ∈ graph →
      TokenIncidence old source → tokenVertex image ∉ forbidden) :
    ∃ target ∈ pool, PointMatch pool books level graph source target ∧ target ∉ range graph ∧
      tokenVertex target ∉ excluded ∧
      ∀ vertex ∈ forbidden, ¬ Pool.Incidence vertex (tokenVertex target) := by
  obtain ⟨data, nonempty, _different, below, descriptor⟩ := coloured.parameters
  have sourceCoordinates := coloured.coordinates_typed closed index
  have sourceCovered : range (parentCoordinates pool source) ⊆ domain graph := coloured.children_eq ▸ covered
  obtain ⟨mappedType, maps, signature⟩ := iso.map_tuple sourceCoordinates sourceCovered
  let mapped := tupleMap graph (parentCoordinates pool source)
  let args := recoverTuple (pathTail (tokenPath source)) mapped
  have newDescriptor : Descriptor pool books (colourSource source) (colourCode source) args :=
    descriptor.recover_coordinates closed index coloured.1.path nonempty below mappedType signature
  have reservoirIn : (⟨colourSource source, pathMinimum (tokenPath source)⟩ₖ : V) ∈ pool :=
    data.2.2.1 ▸ Pool.reservoir_in_pool closed coloured.1.vertex_in coloured.2.1
  have codeIn : colourCode source ∈ pool :=
    Pool.slot_code_in_pool closed coloured.1.vertex_in coloured.2.1 data.2.2.2
  have argsIn : args ∈ pool := newDescriptor.tuple.in_closedPool closed
  obtain ⟨target, targetIn, image, noEdges⟩ := label_image_exists_avoiding closed index graphIn iso coloured.1 coloured.2.1
    reservoirIn (closed.orderedPair codeIn argsIn) excludedIn forbiddenIn forbiddenAtoms compatible
  exact ⟨target, targetIn, coloured_point_match closed index coloured mappedType maps signature image,
    image.fresh, image.avoids, noEdges⟩

theorem coloured_match_exists {order : DefinableGlobalWellOrder V} {pool books level graph source excluded : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (graphIn : graph ∈ pool)
    (iso : PartialIso pool books level graph) (coloured : Coloured pool books level source)
    (covered : coordinateChildren pool books level source ⊆ domain graph) (excludedIn : excluded ∈ pool) :
    ∃ target ∈ pool, PointMatch pool books level graph source target ∧ target ∉ range graph ∧
      tokenVertex target ∉ excluded := by
  obtain ⟨target, targetIn, matched, fresh, avoids, _⟩ := coloured_match_exists_avoiding
    closed index graphIn iso coloured covered excludedIn closed.empty
    (fun _ member => (not_mem_empty member).elim) (fun _ _ _ _ member => not_mem_empty member)
  exact ⟨target, targetIn, matched, fresh, avoids⟩

theorem coloured_extension_exists {order : DefinableGlobalWellOrder V} {pool books level graph source excluded : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (graphIn : graph ∈ pool)
    (iso : PartialIso pool books level graph) (coloured : Coloured pool books level source)
    (covered : coordinateChildren pool books level source ⊆ domain graph)
    (sourceNew : source ∉ domain graph) (excludedIn : excluded ∈ pool) :
    ∃ target ∈ pool, PartialIso pool books level (insert (⟨source, target⟩ₖ : V) graph) ∧
      insert (⟨source, target⟩ₖ : V) graph ∈ pool ∧ tokenVertex target ∉ excluded := by
  obtain ⟨target, targetIn, matched, fresh, avoids⟩ :=
    coloured_match_exists closed index graphIn iso coloured covered excludedIn
  exact ⟨target, targetIn, iso.insert matched sourceNew fresh,
    closed.insert graphIn (closed.orderedPair (coloured.1.in_closedPool closed) targetIn), avoids⟩

end OpenTuring.SetTheory.Supported
