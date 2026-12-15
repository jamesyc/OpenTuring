module
public import OpenTuring.SetTheory.Supported.InducedActions

/-! Literal objects have a concrete singleton-token support. Consequently
the represented stage action contains their actual neighbourhood images. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem SupportedObject.literal {order : DefinableGlobalWellOrder V}
    {pool types books decoders height families label : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (ordinal : IsOrdinal height)
    (positive : (0 : V) ∈ height)
    (raw : ∀ graph ∈ automorphisms pool books height,
      value (value families graph) 0 = atomDerivative pool height graph)
    (labelIn : label ∈ Pool.labels pool) :
    SupportedObject pool types books decoders height families (literal pool label) := by
  have proper : height ≠ 0 := fun zero => not_mem_empty (by simpa only [zero, zero_def] using positive)
  let token : V := ⟨label, ({height} : V)⟩ₖ
  have tokenType : TokenAt pool height token := TokenAt.code closed heightIn
    ((Pool.mem_labels ..).mp labelIn).1 (PathAt.singleton ordinal proper)
    (Or.inr ((Pool.mem_labels ..).mp labelIn).2) (fun zero => (proper zero).elim)
  refine ⟨Retained.literal closed positive labelIn, {token}, ?_, ?_, ?_⟩
  · simpa using (InternallyFinite.empty (V := V)).insert token
  · intro other member
    exact (mem_singleton_iff.mp member).symm ▸ (mem_tokens ..).mpr tokenType
  · intro graph graphIn fixed
    have auto := (mem_automorphisms ..).mp graphIn
    exact movePreobject_literal closed heightIn ordinal proper auto (raw graph graphIn)
      ((labelDerivative_entry ..).mpr ⟨labelIn, labelIn, fixed token (mem_singleton_iff.mpr rfl)⟩)

theorem stageAction_literal {order : DefinableGlobalWellOrder V}
    {outer pool types books decoders height families graph label : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (ordinal : IsOrdinal height)
    (positive : (0 : V) ∈ height)
    (outerClosed : ClosedPool order outer) (poolInOuter : pool ∈ outer) (heightInOuter : height ∈ outer)
    (earlier : ∀ beta ∈ height, beta ≠ 0 → value types beta ∈ outer)
    (raw : ∀ graph ∈ automorphisms pool books height,
      value (value families graph) 0 = atomDerivative pool height graph)
    (labelIn : label ∈ Pool.labels pool) :
    (⟨literal pool label, movePreobject (value families graph) (literal pool label)⟩ₖ : V) ∈
      stageAction (stageObjects outer pool types books decoders height families) families graph := by
  apply stageAction_entry.mpr
  exact ⟨(SupportedObject.literal closed heightIn ordinal positive raw labelIn).in_stage
    outerClosed poolInOuter heightInOuter earlier, rfl⟩

end OpenTuring.SetTheory.Supported
