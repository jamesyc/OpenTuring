module
public import OpenTuring.SetTheory.Supported.BookPrefixes
public import OpenTuring.SetTheory.Supported.Retained

/-! The inverse relation and retained preobjects depend only on the
strictly earlier represented type, code, and decoder values. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem typeAt_congr {pool first second level : V}
    (same : level ≠ 0 → value first level = value second level) : typeAt pool first level = typeAt pool second level := by
  by_cases raw : level = 0
  · simp only [raw, typeAt_zero]
  · rw [typeAt_proper raw, typeAt_proper raw, same raw]

theorem preobject_prefix_congr {pool first second height object : V}
    (same : ∀ level ∈ height, level ≠ 0 → value first level = value second level) :
    Preobject pool first height object ↔ Preobject pool second height object := by
  have forward {one two : V} (agrees : ∀ level ∈ height, level ≠ 0 → value one level = value two level)
      (formed : Preobject pool one height object) : Preobject pool two height object := by
    refine ⟨formed.1, formed.2.1, fun nonempty => ?_⟩
    obtain ⟨below, typed⟩ := formed.2.2 nonempty
    exact ⟨below, typeAt_congr (agrees _ below) ▸ typed⟩
  exact ⟨forward same, forward (fun level member proper => (same level member proper).symm)⟩

theorem descriptorPair_books_congr {pool first second level pair : V}
    (same : level ≠ 0 → value first level = value second level) :
    DescriptorPair pool first level pair ↔ DescriptorPair pool second level pair :=
  and_congr Iff.rfl (descriptor_books_congr same)

theorem alternate_books_congr {pool first second graph beta delta X : V}
    (same : beta ≠ 0 → value first beta = value second beta) :
    alternate pool first graph beta delta X = alternate pool second graph beta delta X := by
  apply mem_ext_iff.mpr
  intro object
  simp only [mem_alternate, ChosenLabel, descriptorPair_books_congr same]

theorem inverse_prefix_congr {pool firstTypes secondTypes firstBooks secondBooks firstDecoders secondDecoders height source target : V}
    (types : ∀ level ∈ height, level ≠ 0 → value firstTypes level = value secondTypes level)
    (books : ∀ level ∈ height, level ≠ 0 → value firstBooks level = value secondBooks level)
    (decoders : ∀ level ∈ height, value firstDecoders level = value secondDecoders level) :
    Inverse pool firstTypes firstBooks firstDecoders height source target ↔
      Inverse pool secondTypes secondBooks secondDecoders height source target := by
  have forward {t1 t2 b1 b2 d1 d2 : V}
      (sameT : ∀ level ∈ height, level ≠ 0 → value t1 level = value t2 level)
      (sameB : ∀ level ∈ height, level ≠ 0 → value b1 level = value b2 level)
      (sameD : ∀ level ∈ height, value d1 level = value d2 level)
      (step : Inverse pool t1 b1 d1 height source target) : Inverse pool t2 b2 d2 height source target := by
    have below := (step.target.2.2 step.target_nonempty).1
    refine ⟨(preobject_prefix_congr sameT).mp step.source, (preobject_prefix_congr sameT).mp step.target,
      step.2.2.1, step.source_nonempty, step.target_nonempty, step.2.2.2.2.2.1, ?_⟩
    rw [← sameD _ below, ← alternate_books_congr (sameB _ below)]
    exact step.specification
  exact ⟨forward types books decoders,
    forward (fun level member proper => (types level member proper).symm)
      (fun level member proper => (books level member proper).symm) (fun level member => (decoders level member).symm)⟩

theorem retained_prefix_congr {pool firstTypes secondTypes firstBooks secondBooks firstDecoders secondDecoders height object : V}
    (types : ∀ level ∈ height, level ≠ 0 → value firstTypes level = value secondTypes level)
    (books : ∀ level ∈ height, level ≠ 0 → value firstBooks level = value secondBooks level)
    (decoders : ∀ level ∈ height, value firstDecoders level = value secondDecoders level) :
    Retained pool firstTypes firstBooks firstDecoders height object ↔
      Retained pool secondTypes secondBooks secondDecoders height object := by
  have relations : Inverse pool firstTypes firstBooks firstDecoders height =
      Inverse pool secondTypes secondBooks secondDecoders height :=
    funext fun source => funext fun target => propext (inverse_prefix_congr types books decoders)
  simp only [Retained, preobject_prefix_congr types, relations]

end OpenTuring.SetTheory.Supported
