module

public import OpenTuring.Encoding.LookupTree.Chunks
public import NFCS149.Controller.IndexedData
public import NFCS149.Controller.Routes

/-! Routes refer to the checked segment table by bounded indices. This keeps
route validation separate from finite replay and avoids repeating the latter.
-/

@[expose] public section
namespace NFCS149.Controller

def segmentAt (index : SegmentIndex) : Segment :=
  (checkedChunks.get (index.val / 32)).val.getD
    (index.val % 32) segment0

/-- The optimized lookup selects exactly the original segment. In particular
it never uses a padded leaf or the fallback for the final short chunk. -/
theorem segmentAt_eq (index : SegmentIndex) :
    segmentAt index = segments[index.val]'(by rw [segments_length]; exact index.isLt) :=
  checkedChunks.get_chunk_eq Subtype.val (width := 32) (count := 101) (by decide)
    orderedChunks_flatten orderedChunks_full index.val
    (by rw [segments_length]; exact index.isLt) (by have h := index.isLt; omega) segment0

theorem segmentAt_checked (index : SegmentIndex) : (segmentAt index).check = true := by
  rw [segmentAt_eq]
  exact segment_checked _ (List.getElem_mem _)

def indexedRoute (indices : List (SegmentIndex × Option (Fin 8))) : Route :=
  indices.map (fun item => (segmentAt item.1, item.2))

theorem indexedRoute_checked (indices : List (SegmentIndex × Option (Fin 8))) :
    ∀ item ∈ indexedRoute indices, item.1.check = true := by
  intro item member
  obtain ⟨⟨index, extra⟩, _, rfl⟩ := List.mem_map.mp member
  exact segmentAt_checked index

end NFCS149.Controller
