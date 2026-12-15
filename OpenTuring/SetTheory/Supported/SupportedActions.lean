module
public import OpenTuring.SetTheory.Supported.PreobjectActions

/-! Actual transport of finite supports closes the represented stage
under its group action. The action laws are inherited from lower graphs. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem SupportedObject.act {order : DefinableGlobalWellOrder V}
    {pool types books decoders height families graph object : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool)
    (laws : LowerActionLaws pool types books height families)
    (compatible : ∀ graph ∈ automorphisms pool books height,
      AlternatesCompatible pool types books decoders height (value families graph))
    (graphIn : graph ∈ automorphisms pool books height)
    (supported : SupportedObject pool types books decoders height families object) :
    SupportedObject pool types books decoders height families (preobjectAct families graph object) := by
  have auto := (mem_automorphisms ..).mp graphIn
  have reverseIn := (mem_automorphisms ..).mpr auto.reverse
  obtain ⟨retained, support, finite, typed, fixes⟩ := supported
  have movedRetained := retained.move (laws.permutations graph graphIn) (laws.reversed auto)
    (compatible graph graphIn) (compatible _ reverseIn)
  have movedSupport := laws.action.transport_support (automorphism_family closed heightIn books)
    retained.1 fixes typed graphIn
  exact ⟨movedRetained, image graph support,
    auto.image_finite finite (fun token member => (mem_tokens ..).mp (typed token member)),
    auto.permutation.image_subset, movedSupport⟩

theorem stage_groupAction {order : DefinableGlobalWellOrder V}
    {outer pool types books decoders height families : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool)
    (outerClosed : ClosedPool order outer) (poolInOuter : pool ∈ outer) (heightInOuter : height ∈ outer)
    (earlier : ∀ beta ∈ height, beta ≠ 0 → value types beta ∈ outer)
    (laws : LowerActionLaws pool types books height families)
    (compatible : ∀ graph ∈ automorphisms pool books height,
      AlternatesCompatible pool types books decoders height (value families graph)) :
    GroupAction (tokens pool height) (automorphisms pool books height)
      (fun object => object ∈ stageObjects outer pool types books decoders height families) (preobjectAct families) where
  preserves := fun _ graphIn _ member =>
    ((mem_stageObjects.mp member).2.act closed heightIn laws compatible graphIn).in_stage
      outerClosed poolInOuter heightInOuter earlier
  identity := fun _ member => laws.action.identity _ (mem_stageObjects.mp member).2.1.1
  compose := fun _ firstIn _ secondIn _ member =>
    laws.action.compose _ firstIn _ secondIn _ (mem_stageObjects.mp member).2.1.1

theorem object_stabilizer {order : DefinableGlobalWellOrder V}
    {pool types books height families object : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool)
    (laws : LowerActionLaws pool types books height families) (formed : Preobject pool types height object) :
    SubgroupPredicate (automorphisms pool books height)
      (fun graph => preobjectAct families graph object = object) :=
  laws.action.stabilizer (automorphism_family closed heightIn books) formed

end OpenTuring.SetTheory.Supported
