module
public import OpenTuring.SetTheory.Supported.RetainedComprehension
public import OpenTuring.SetTheory.Supported.RetainedImages
public import OpenTuring.SetTheory.Actions.Support

/-! The represented stage consists of exactly the retained preobjects
in the outer pool with an internally finite token support. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def ObjectSupport (pool books height families object support : V) : Prop :=
  Supports (automorphisms pool books height)
    (fun graph => movePreobject (value families graph) object = object) support

def SupportedObject (pool types books decoders height families object : V) : Prop :=
  Retained pool types books decoders height object ∧ ∃ support,
    InternallyFinite support ∧ support ⊆ tokens pool height ∧ ObjectSupport pool books height families object support

theorem objectSupport_defined (pool books height families : V) :
    ℒₛₑₜ-relation[V] (ObjectSupport pool books height families) := by
  let _ := movePreobject_defined (V := V)
  let _ := fixes_defined (V := V)
  unfold ObjectSupport Supports
  definability

theorem supportedObject_defined (pool types books decoders height families : V) :
    ℒₛₑₜ-predicate[V] (SupportedObject pool types books decoders height families) := by
  let _ := retained_defined pool types books decoders height
  let _ := internallyFinite_defined (V := V)
  let _ := objectSupport_defined pool books height families
  unfold SupportedObject
  definability

noncomputable def stageObjects (outer pool types books decoders height families : V) : V :=
  sep outer (SupportedObject pool types books decoders height families)
    (supportedObject_defined pool types books decoders height families)

theorem mem_stageObjects {outer pool types books decoders height families object : V} :
    object ∈ stageObjects outer pool types books decoders height families ↔
      object ∈ outer ∧ SupportedObject pool types books decoders height families object := mem_sep_iff

theorem SupportedObject.in_stage {order : DefinableGlobalWellOrder V}
    {outer pool types books decoders height families object : V}
    (closed : ClosedPool order outer) (poolIn : pool ∈ outer) (heightIn : height ∈ outer)
    (earlier : ∀ level ∈ height, level ≠ 0 → value types level ∈ outer)
    (supported : SupportedObject pool types books decoders height families object) :
    object ∈ stageObjects outer pool types books decoders height families :=
  mem_stageObjects.mpr ⟨supported.1.1.in_outer closed poolIn heightIn earlier, supported⟩

theorem SupportedObject.empty (pool types books decoders height families : V) :
    SupportedObject pool types books decoders height families (emptyPreobject : V) := by
  refine ⟨Retained.empty .., ∅, InternallyFinite.empty, empty_subset _, ?_⟩
  intro graph _ _
  exact movePreobject_empty _

theorem objectSupport_distinguished {pool books height families level X support : V}
    (stable : ∀ graph ∈ automorphisms pool books height, Fixes graph support →
      image (value (value families graph) level) X = X) :
    ObjectSupport pool books height families (preobjectCode level X) support := by
  intro graph graphIn fixed
  by_cases empty : X = ∅
  · simp only [empty, preobjectCode_empty, movePreobject_empty]
  · rw [movePreobject, preobjectCode_nonempty empty, kpair.π₁_kpair, kpair.π₂_kpair,
      stable graph graphIn fixed, preobjectCode_nonempty empty]

theorem objectSupport_inverse {order : DefinableGlobalWellOrder V}
    {pool types books decoders height families original previous support : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool)
    (codes : ∀ beta ∈ height, beta ≠ 0 → value books beta ⊆ pool)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (permutations : ∀ graph ∈ automorphisms pool books height, ∀ beta ∈ height,
      Permutation (typeAt pool types beta) (value (value families graph) beta))
    (compatible : ∀ graph ∈ automorphisms pool books height,
      AlternatesCompatible pool types books decoders height (value families graph))
    (step : Inverse pool types books decoders height original previous)
    (supported : ObjectSupport pool books height families original support) :
    ObjectSupport pool books height families previous support := by
  intro graph graphIn fixed
  have moved := step.move (permutations graph graphIn) (compatible graph graphIn)
  rw [supported graph graphIn fixed] at moved
  exact Inverse.unique closed heightIn codes decoding moved step

end OpenTuring.SetTheory.Supported
