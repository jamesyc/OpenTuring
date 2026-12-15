module
public import OpenTuring.SetTheory.Supported.TypedOperations

/-! Uniform first-order definitions of the elementary supported-object
operations. Both stage indices and object arguments vary in these definitions;
the tower and its host order remain parameters. No validity condition on a
stage is needed for definability of the total selectors. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem objectExtension_uniform_defined (pool books decoders : V) :
    ℒₛₑₜ-function₂[V] (fun object level => objectExtension pool books decoders object level) :=
  Language.DefinableFunction₅.comp (hF := objectExtension_defines.to_definable)
    (Language.DefinableFunction.const pool) (Language.DefinableFunction.const books)
    (Language.DefinableFunction.const decoders) (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1)

theorem extensionChoice_uniform_defined (order : DefinableGlobalWellOrder V)
    (pool books decoders : V) :
    ℒₛₑₜ-function₃[V] (extensionChoice order pool books decoders) := by
  let domain := fun context : V => kpair.π₁ context
  let condition := fun context object : V =>
    objectExtension pool books decoders object (kpair.π₁ (kpair.π₂ context)) =
      kpair.π₂ (kpair.π₂ context)
  have domainDefined : ℒₛₑₜ-function₁[V] domain := by unfold domain; definability
  have conditionDefined : ℒₛₑₜ-relation[V] condition := by
    unfold condition
    exact Language.DefinableRel.comp
      (Language.DefinableFunction₂.comp (hF := objectExtension_uniform_defined pool books decoders)
        (Language.DefinableFunction.projection 1) (by definability)) (by definability)
  have same (objects level contents : V) :
      extensionChoice order pool books decoders objects level contents =
        order.pick domain condition domainDefined conditionDefined (⟨objects,⟨level,contents⟩ₖ⟩ₖ : V) := by
    apply order.pick_congr
    · simp only [domain,kpair.π₁_kpair]
    · intro object _
      simp only [condition,kpair.π₁_kpair,kpair.π₂_kpair]
  have encoded : ℒₛₑₜ-function₃[V] (fun objects level contents : V =>
      order.pick domain condition domainDefined conditionDefined (⟨objects,⟨level,contents⟩ₖ⟩ₖ : V)) := by
    let _ := order.pick_defined domainDefined conditionDefined
    definability
  exact encoded.of_iff fun values => by
    change values 0 = extensionChoice order pool books decoders (values 1) (values 2) (values 3) ↔ _
    rw [same]
    rfl

namespace Tower.TypedOperations

variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem unordered_uniform_defined :
    ℒₛₑₜ-function₄[V] (unorderedObject ladder top) := by
  let _ := extensionChoice_uniform_defined order (pool ladder top) (books ladder top) (decoders ladder top)
  unfold unorderedObject
  definability

theorem intersection_uniform_defined :
    ℒₛₑₜ-function₄[V] (intersectionObject ladder top) := by
  let _ := extensionChoice_uniform_defined order (pool ladder top) (books ladder top) (decoders ladder top)
  let _ := objectExtension_uniform_defined (pool ladder top) (books ladder top) (decoders ladder top)
  unfold intersectionObject
  definability

theorem complement_uniform_defined :
    ℒₛₑₜ-function₃[V] (complementObject ladder top) := by
  let _ := extensionChoice_uniform_defined order (pool ladder top) (books ladder top) (decoders ladder top)
  let _ := objectExtension_uniform_defined (pool ladder top) (books ladder top) (decoders ladder top)
  unfold complementObject
  definability

end Tower.TypedOperations
end OpenTuring.SetTheory.Supported
