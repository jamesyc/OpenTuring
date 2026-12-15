module
public import OpenTuring.SetTheory.Graphs.BijectionConditions

/-! Reindexing a bounded relation through an exact image of its target.
The image map need not be surjective outside the displayed target set. -/
@[expose] public section
namespace OpenTuring.SetTheory.Graphs.RelationBijection
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V]
variable {source target image : V} {relation : V → V → Prop} {map : V → V}

theorem total_reindex
    (imageSpec : ∀ point, point ∈ image ↔ ∃ preimage ∈ target, point = map preimage)
    (total : Total source image relation) : Total source target (fun first second => relation first (map second)) := by
  intro point pointIn
  obtain ⟨value,valueIn,edge⟩ := total point pointIn
  obtain ⟨preimage,preimageIn,same⟩ := (imageSpec value).mp valueIn
  exact ⟨preimage,preimageIn,by simpa only [same] using edge⟩

theorem onto_reindex
    (imageSpec : ∀ point, point ∈ image ↔ ∃ preimage ∈ target, point = map preimage)
    (onto : Onto source image relation) : Onto source target (fun first second => relation first (map second)) := by
  intro point pointIn
  exact onto (map point) ((imageSpec _).mpr ⟨point,pointIn,rfl⟩)

theorem reflects_reindex
    (imageSpec : ∀ point, point ∈ image ↔ ∃ preimage ∈ target, point = map preimage)
    (injective : ∀ first ∈ target, ∀ second ∈ target, map first = map second → first = second)
    (reflects : ReflectsEquality source image relation) :
    ReflectsEquality source target (fun first second => relation first (map second)) := by
  intro first firstIn second secondIn other otherIn partner partnerIn edge otherEdge
  have same := reflects first firstIn (map second) ((imageSpec _).mpr ⟨second,secondIn,rfl⟩)
    other otherIn (map partner) ((imageSpec _).mpr ⟨partner,partnerIn,rfl⟩) edge otherEdge
  exact same.trans ⟨injective second secondIn partner partnerIn,congrArg map⟩

end OpenTuring.SetTheory.Graphs.RelationBijection
