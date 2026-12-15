module
public import OpenTuring.SetTheory.Supported.ObjectExtensions
public import OpenTuring.SetTheory.Order.DefaultSelection

/-! Actual total selection of a supported object with a prescribed lower
extension. Selection is bounded by a represented object domain. When there
is no object with the requested extension, the least domain element is used.
The selector is a definable function, and its specification only needs the
existence of the requested object; tower comprehension supplies that fact
for the concrete operations in `TypedOperations`. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem objectExtension_at_defined (pool books decoders level : V) :
    ℒₛₑₜ-function₁[V] (fun object => objectExtension pool books decoders object level) :=
  Language.DefinableFunction₅.comp (hF := objectExtension_defines.to_definable)
    (by definability) (by definability) (by definability) (by definability) (by definability)

theorem extensionCondition_defined (pool books decoders level : V) :
    ℒₛₑₜ-relation[V] (fun contents object => objectExtension pool books decoders object level = contents) :=
  Language.DefinableRel.comp
    (Language.DefinableFunction₁.comp (hF := objectExtension_at_defined pool books decoders level)
      (Language.DefinableFunction.projection 1))
    (Language.DefinableFunction.projection 0)

noncomputable def extensionChoice (order : DefinableGlobalWellOrder V)
    (pool books decoders domain level contents : V) : V :=
  order.pick (fun _ => domain)
    (fun contents object => objectExtension pool books decoders object level = contents)
    (Language.DefinableFunction.const domain) (extensionCondition_defined pool books decoders level) contents

theorem extensionChoice_defined (order : DefinableGlobalWellOrder V)
    (pool books decoders domain level : V) :
    ℒₛₑₜ-function₁[V] (extensionChoice order pool books decoders domain level) :=
  order.pick_defined (Language.DefinableFunction.const domain) (extensionCondition_defined pool books decoders level)

theorem extensionChoice_mem (order : DefinableGlobalWellOrder V)
    (pool books decoders domain level contents : V) (nonempty : ∃ object, object ∈ domain) :
    extensionChoice order pool books decoders domain level contents ∈ domain :=
  order.pick_mem (domain := fun _ => domain) (context := contents)
    (Language.DefinableFunction.const domain) (extensionCondition_defined pool books decoders level) nonempty

theorem extensionChoice_spec (order : DefinableGlobalWellOrder V)
    (pool books decoders domain level contents : V)
    (witness : ∃ object ∈ domain, objectExtension pool books decoders object level = contents) :
    objectExtension pool books decoders
      (extensionChoice order pool books decoders domain level contents) level = contents :=
  order.pick_spec (Language.DefinableFunction.const domain) (extensionCondition_defined pool books decoders level) witness

theorem extensionChoice_fallback (order : DefinableGlobalWellOrder V)
    (pool books decoders domain level contents : V)
    (missing : ¬∃ object ∈ domain, objectExtension pool books decoders object level = contents) :
    extensionChoice order pool books decoders domain level contents = order.leastMember domain :=
  order.pick_fallback (Language.DefinableFunction.const domain) (extensionCondition_defined pool books decoders level) missing

end OpenTuring.SetTheory.Supported
