module
public import OpenTuring.SetTheory.Graphs.EndEmbeddingSubsets
public import OpenTuring.SetTheory.Choice.DependentOnTuples

/-! Transfer dependent choice through a membership end embedding using a covering carrier. -/
public section

open OpenTuring.SetTheory.Coding.FormulaWords
namespace OpenTuring.SetTheory.MembershipEndEmbedding
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Choice
variable {V M : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (j : MembershipEndEmbedding V M)
local notation "f" => j.toEmbedding

/-- Every serial relation on the image carrier comes from a ground relation.
The image of its branch runs along the extension's own ω. -/
theorem map_pointedOn {C : V} (relations : j.PreservesSubsets (C ×ˢ C)) (dc : PointedOn C) :
    PointedOn (f C) := by
  intro R a inside ha serial
  unfold PreservesSubsets at relations
  obtain ⟨r, bound, rfl⟩ := relations R ((j.map_product C C).symm ▸ inside)
  obtain ⟨start, hs, rfl⟩ := (j.mem_image_iff _ _).mp ha
  have next (x : V) (hx : x ∈ C) : ∃ y ∈ C, (⟨x,y⟩ₖ : V) ∈ r := by
    obtain ⟨z, hz, edge⟩ := serial (f x) ((j.mem_iff x C).mpr hx)
    obtain ⟨y, hy, rfl⟩ := (j.mem_image_iff _ _).mp hz
    exact ⟨y, hy, (j.edge_iff _ _ _).mp edge⟩
  obtain ⟨s, fn, first, step⟩ := dc r start bound hs next
  refine ⟨f s, j.map_omega ▸ j.map_function fn, ?_, ?_⟩
  · simpa only [zero_def, j.map_empty] using (j.edge_iff s 0 start).mpr first
  · intro n hn x y nx sy
    obtain ⟨i, hi, rfl⟩ := (j.mem_image_iff _ _).mp (j.map_omega.symm ▸ hn)
    have mapped := j.map_function fn
    obtain ⟨u, _, rfl⟩ := (j.mem_image_iff _ _).mp (mem_of_mem_functions mapped nx).2
    obtain ⟨v, _, rfl⟩ := (j.mem_image_iff _ _).mp (mem_of_mem_functions mapped sy).2
    apply (j.edge_iff r u v).mpr
    apply step i hi u v ((j.edge_iff s i u).mp nx)
    exact (j.edge_iff s (SetTheory.succ i) v).mp (by simpa only [j.map_succ] using sy)

/-- To transfer full dependent choice, code pairs in the ground carrier,
enumerate its finite tuples in the extension and cover all sets there. -/
theorem pointed_of_preserved_carrier {C square : V} (dc : PointedOn C)
    (subsets : j.PreservesSubsets C) (pairs : square ∈ (C ×ˢ C) ^ C) (onto : range square = C ×ˢ C)
    {words : M} (tuples : words ∈ tupleUniverse (f C) ^ f C) (allTuples : range words = tupleUniverse (f C))
    (covers : ∀ S : M, IsNonempty S → OrdinalCover (f C) S) : PointedDC M :=
  pointed_of_tuple_choice ((j.map_pointedOn (PreservesSubsets.of_surjection j subsets pairs onto) dc).of_surjection tuples allTuples) covers

end OpenTuring.SetTheory.MembershipEndEmbedding
