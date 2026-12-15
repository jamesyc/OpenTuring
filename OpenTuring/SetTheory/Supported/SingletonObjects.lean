module
public import OpenTuring.SetTheory.Supported.Retained
public import OpenTuring.SetTheory.Graphs.SingletonImages

/-! The singleton operation is the literal distinguished preobject code.
Its injectivity and action law do not use a selected representative. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def singletonObject (level object : V) : V := preobjectCode level ({object} : V)

theorem singletonObject_defined : ℒₛₑₜ-function₂[V] (singletonObject : V → V → V) := by
  let _ := preobjectCode_defines (V := V) |>.to_definable
  unfold singletonObject
  definability

@[simp] theorem singletonObject_level (level object : V) : kpair.π₁ (singletonObject level object) = level := by
  rw [singletonObject, preobjectCode_nonempty (by simp), kpair.π₁_kpair]

@[simp] theorem singletonObject_contents (level object : V) : kpair.π₂ (singletonObject level object) = ({object} : V) :=
  preobjectCode_contents ..

@[simp] theorem singletonObject_extension (pool books decoders level object : V) :
    objectExtension pool books decoders (singletonObject level object) level = ({object} : V) := by
  simpa only [singletonObject_level, singletonObject_contents] using
    (objectExtension_distinguished pool books decoders (singletonObject level object))

theorem singletonObject_injective {level first second : V}
    (same : singletonObject level first = singletonObject level second) : first = second := by
  have contents := congrArg kpair.π₂ same
  simp only [singletonObject_contents] at contents
  exact mem_singleton_iff.mp (contents ▸ (mem_singleton_iff.mpr rfl : first ∈ ({first} : V)))

theorem singletonObject_move {maps level first second : V} (function : IsFunction (value maps level))
    (entry : (⟨first, second⟩ₖ : V) ∈ value maps level) :
    movePreobject maps (singletonObject level first) = singletonObject level second := by
  rw [movePreobject, singletonObject_level, singletonObject_contents, relationImage_singleton_of_entry function entry]
  rfl

theorem singletonObject_at_defined (level : V) : ℒₛₑₜ-function₁[V] (singletonObject level) :=
  Language.DefinableFunction₂.comp (F := singletonObject) (hF := singletonObject_defined)
    (Language.DefinableFunction.const level) (Language.DefinableFunction.projection 0)

noncomputable def singletonImage (level source : V) : V :=
  repl (singletonObject level) (singletonObject_at_defined level) source

theorem mem_singletonImage {level source object : V} : object ∈ singletonImage level source ↔
    ∃ point ∈ source, object = singletonObject level point := repl_spec _

theorem singletonImage_defined : ℒₛₑₜ-function₂[V] (singletonImage : V → V → V) := by
  let _ := singletonObject_defined (V := V)
  have encoded : ℒₛₑₜ-relation₃[V] (fun out level source =>
      ∀ object, object ∈ out ↔ ∃ point ∈ source, object = singletonObject level point) := by definability
  exact encoded.of_iff fun v => by
    change v 0 = singletonImage (v 1) (v 2) ↔ _
    rw [mem_ext_iff]
    simp only [mem_singletonImage]

end OpenTuring.SetTheory.Supported
