module
public import OpenTuring.SetTheory.Supported.DerivativeChains
public import OpenTuring.SetTheory.Supported.Markers

/-! Marker preservation under the actual represented support lifting.
The source path is retained in the merged chain path, including the earlier
point required for label markers. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem liftChainToken_marked {levels count token marker : V}
    (marked : Marked marker token) : Marked marker (liftChainToken levels count token) := by
  simp only [liftChainToken, Marked, mergeToken_path, mergeToken_vertex]
  refine ⟨mem_union_iff.mpr (.inl marked.1), ?_⟩
  intro label
  obtain ⟨earlier, member, below⟩ := marked.2 label
  exact ⟨earlier, mem_union_iff.mpr (.inl member), below⟩

theorem liftChainSupport_marked {pool levels count points marker : V}
    (marked : ∀ token ∈ points, Marked marker token) :
    ∀ token ∈ liftChainSupport pool levels count points, Marked marker token := by
  intro token member
  obtain ⟨source, inside, _, rfl⟩ := (liftChainSupport_member ..).mp member
  exact liftChainToken_marked (marked source inside)

end OpenTuring.SetTheory.Supported
