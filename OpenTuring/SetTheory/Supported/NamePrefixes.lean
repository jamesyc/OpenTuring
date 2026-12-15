module
public import OpenTuring.SetTheory.Supported.ActionPrefixes
public import OpenTuring.SetTheory.Supported.NamedDecoder

/-! Small patterns, names, and total orbit decoders are unchanged by a
history extension that preserves all preceding represented values. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem patternEntries_prefix_congr {small pool types firstBooks secondBooks firstDecoders secondDecoders height object : V}
    (books : ∀ beta ∈ height, beta ≠ 0 → value firstBooks beta = value secondBooks beta)
    (decoders : ∀ beta ∈ height, value firstDecoders beta = value secondDecoders beta)
    (formed : Preobject pool types height object) :
    patternEntries small pool firstBooks firstDecoders object =
      patternEntries small pool secondBooks secondDecoders object := by
  apply mem_ext_iff.mpr
  intro pair
  by_cases empty : kpair.π₂ object = ∅
  · simp [mem_patternEntries, empty]
  · have below := (formed.2.2 empty).1
    simp only [mem_patternEntries, descriptorPair_books_congr (books _ below), decoders _ below]

theorem pattern_prefix_congr {small pool types firstBooks secondBooks firstDecoders secondDecoders height object : V}
    (books : ∀ beta ∈ height, beta ≠ 0 → value firstBooks beta = value secondBooks beta)
    (decoders : ∀ beta ∈ height, value firstDecoders beta = value secondDecoders beta)
    (formed : Preobject pool types height object) :
    pattern small pool firstBooks firstDecoders object = pattern small pool secondBooks secondDecoders object := by
  unfold pattern
  rw [patternEntries_prefix_congr books decoders formed]

theorem name_prefix_congr {small pool types firstBooks secondBooks firstDecoders secondDecoders height families objects object code : V}
    (books : ∀ beta ∈ height, beta ≠ 0 → value firstBooks beta = value secondBooks beta)
    (decoders : ∀ beta ∈ height, value firstDecoders beta = value secondDecoders beta)
    (formed : ∀ object ∈ objects, Preobject pool types height object) :
    Name small pool firstBooks firstDecoders height families objects object code ↔
      Name small pool secondBooks secondDecoders height families objects object code := by
  by_cases inside : object ∈ objects
  · simp only [Name, inside, true_and, objectSupport_books_congr books,
      pattern_prefix_congr books decoders (formed object inside)]
  · simp only [Name, inside, false_and]

theorem names_prefix_congr {next small pool types firstBooks secondBooks firstDecoders secondDecoders height families objects : V}
    (books : ∀ beta ∈ height, beta ≠ 0 → value firstBooks beta = value secondBooks beta)
    (decoders : ∀ beta ∈ height, value firstDecoders beta = value secondDecoders beta)
    (formed : ∀ object ∈ objects, Preobject pool types height object) :
    names next small pool firstBooks firstDecoders height families objects =
      names next small pool secondBooks secondDecoders height families objects := by
  apply mem_ext_iff.mpr
  intro code
  simp only [mem_names, name_prefix_congr books decoders formed]

theorem namedRead_prefix_congr {small pool types firstBooks secondBooks firstDecoders secondDecoders height families objects pair output : V}
    (books : ∀ beta ∈ height, beta ≠ 0 → value firstBooks beta = value secondBooks beta)
    (decoders : ∀ beta ∈ height, value firstDecoders beta = value secondDecoders beta)
    (formed : ∀ object ∈ objects, Preobject pool types height object) :
    NamedRead small pool firstBooks firstDecoders height families objects pair output ↔
      NamedRead small pool secondBooks secondDecoders height families objects pair output := by
  simp only [NamedRead, name_prefix_congr books decoders formed, automorphisms_books_congr books]

theorem namedDecoder_prefix_congr {next small pool types firstBooks secondBooks firstDecoders secondDecoders height families objects : V}
    (books : ∀ beta ∈ height, beta ≠ 0 → value firstBooks beta = value secondBooks beta)
    (decoders : ∀ beta ∈ height, value firstDecoders beta = value secondDecoders beta)
    (formed : ∀ object ∈ objects, Preobject pool types height object) :
    namedDecoder next small pool firstBooks firstDecoders height families objects =
      namedDecoder next small pool secondBooks secondDecoders height families objects := by
  apply mem_ext_iff.mpr
  intro point
  simp only [namedDecoder, mem_boundedRelationGraph, names_prefix_congr books decoders formed,
    namedRead_prefix_congr books decoders formed]

end OpenTuring.SetTheory.Supported
