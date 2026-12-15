module
public import OpenTuring.SetTheory.Supported.Tower

/-! Every proper-level extension of an actual tower object stays in that
level. Consequently bounded agreement is sufficient for extensionality. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem extension_typed {height level object : V} (heightIn : height ∈ succ (top : V))
    (heightProper : height ≠ 0) (levelProper : level ≠ 0) (below : level ∈ height)
    (objectIn : object ∈ value (types ladder top) height) :
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object level ⊆
      value (types ladder top) level := by
  classical
  have formed := ((ordinary ladder top heightIn heightProper).supported object objectIn).1.1
  intro x member
  by_cases distinguished : level = kpair.π₁ object
  · rw [distinguished,objectExtension_distinguished] at member
    have populated : kpair.π₂ object ≠ ∅ := fun empty => not_mem_empty (empty ▸ member)
    have typed := (formed.2.2 populated).2 x member
    simpa only [← distinguished,typeAt_proper levelProper] using typed
  · rw [objectExtension_alternate distinguished levelProper] at member
    obtain ⟨label,chosen,rfl⟩ := mem_alternate.mp member
    exact (ordinary ladder top (top.succ.ordinal.toIsTransitive.transitive _ heightIn _ below)
      levelProper).literals label chosen.1

theorem extensionality_on {height level first second : V}
    (heightIn : height ∈ succ (top : V)) (proper : height ≠ 0) (below : level ∈ height) (levelProper : level ≠ 0)
    (firstIn : first ∈ value (types ladder top) height) (secondIn : second ∈ value (types ladder top) height)
    (same : ∀ x ∈ value (types ladder top) level,
      x ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) first level ↔
        x ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) second level) :
    first = second := by
  apply extensionality ladder top heightIn proper below levelProper firstIn secondIn
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro member
    exact (same x (extension_typed ladder top heightIn proper levelProper below firstIn x member)).mp member
  · intro member
    exact (same x (extension_typed ladder top heightIn proper levelProper below secondIn x member)).mpr member

theorem empty_mem {height : V} (heightIn : height ∈ succ (top : V)) (proper : height ≠ 0) :
    (emptyPreobject : V) ∈ value (types ladder top) height := by
  rw [(equations ladder top heightIn proper).types]
  have poolIn := ladder.level_in_next (le_refl top)
  exact (SupportedObject.empty (pool ladder top) (types ladder top) (books ladder top)
    (decoders ladder top) height (maps ladder top height)).in_stage (ladder.closed top.succ) poolIn
    ((ladder.closed top.succ).transitive.transitive _ poolIn _ (index_in_pool ladder top heightIn))
    (lower_bounds ladder top heightIn)

end OpenTuring.SetTheory.Supported.Tower
