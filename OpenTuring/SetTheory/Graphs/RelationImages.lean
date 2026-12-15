module
public import OpenTuring.SetTheory.Graphs.ReverseGraph
public import OpenTuring.SetTheory.Graphs.FunctionRestriction

/-! Direct images and restrictions of represented relation graphs. -/
@[expose] public section

namespace OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem mem_relationImage {graph source target : V} :
    target ∈ image graph source ↔ ∃ point ∈ source, (⟨point, target⟩ₖ : V) ∈ graph := by
  simp only [image, mem_range_iff, kpair_mem_restrict_iff]
  exact ⟨fun ⟨point, edge, inside⟩ => ⟨point, inside, edge⟩,
    fun ⟨point, inside, edge⟩ => ⟨point, edge, inside⟩⟩

theorem relationImage_mono {graph first second : V} (included : first ⊆ second) :
    image graph first ⊆ image graph second := by
  intro point member
  obtain ⟨source, sourceIn, edge⟩ := mem_relationImage.mp member
  exact mem_relationImage.mpr ⟨source, included source sourceIn, edge⟩

theorem relationImage_subset_range (graph source : V) : image graph source ⊆ range graph := by
  intro target member
  obtain ⟨_, _, edge⟩ := mem_relationImage.mp member
  exact mem_range_of_kpair_mem edge

@[simp] theorem relationImage_empty (graph : V) : image graph (∅ : V) = ∅ := by
  apply mem_ext_iff.mpr
  intro target
  simp [mem_relationImage]

theorem relationImage_nonempty {graph domain target source : V} (function : graph ∈ target ^ domain)
    (typed : source ⊆ domain) (populated : IsNonempty source) : IsNonempty (image graph source) := by
  obtain ⟨point, pointIn⟩ := populated
  obtain ⟨value, _, edge⟩ := exists_of_mem_function function point (typed point pointIn)
  exact ⟨value, mem_relationImage.mpr ⟨point, pointIn, edge⟩⟩

theorem relationImage_compose (first second source : V) :
    image (compose first second) source = image second (image first source) := by
  apply mem_ext_iff.mpr
  intro target
  simp only [mem_relationImage, kpair_mem_compose_iff]
  constructor
  · rintro ⟨x, inside, y, firstEdge, secondEdge⟩
    exact ⟨y, ⟨x, inside, firstEdge⟩, secondEdge⟩
  · rintro ⟨y, ⟨x, inside, firstEdge⟩, secondEdge⟩
    exact ⟨x, inside, y, firstEdge, secondEdge⟩

theorem relationImage_identity {carrier source : V} (included : source ⊆ carrier) :
    image (identity carrier) source = source := by
  apply mem_ext_iff.mpr
  intro target
  rw [mem_relationImage]
  constructor
  · rintro ⟨x, inside, edge⟩
    exact (kpair_mem_identity_iff.mp edge).2 ▸ inside
  · exact fun inside => ⟨target, inside, kpair_mem_identity_iff.mpr ⟨included target inside, rfl⟩⟩

end OpenTuring.SetTheory.Graphs
