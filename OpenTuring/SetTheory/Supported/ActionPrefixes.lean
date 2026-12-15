module
public import OpenTuring.SetTheory.Supported.PreobjectPrefixes
public import OpenTuring.SetTheory.Supported.InducedActions

/-! Extending the represented history does not change an earlier action.
Only actual graph values below the displayed height occur in these laws. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem lowerAction_prefix_congr {pool first second height graph beta : V}
    (same : beta ≠ 0 → value first beta = value second beta) :
    lowerAction pool first height graph beta = lowerAction pool second height graph beta := by
  classical
  by_cases raw : beta = 0
  · simp only [lowerAction, raw, ite_true]
  · simp only [lowerAction, raw, ite_false, same raw]

theorem lowerFamily_prefix_congr {pool first second height graph : V}
    (same : ∀ beta ∈ height, beta ≠ 0 → value first beta = value second beta) :
    lowerFamily pool first height graph = lowerFamily pool second height graph := by
  apply mem_ext_iff.mpr
  intro point
  simp only [lowerFamily, mem_parameterGraph]
  constructor
  · rintro ⟨beta, betaIn, shape⟩
    exact ⟨beta, betaIn, (lowerAction_prefix_congr (same beta betaIn)) ▸ shape⟩
  · rintro ⟨beta, betaIn, shape⟩
    exact ⟨beta, betaIn, (lowerAction_prefix_congr (same beta betaIn)).symm ▸ shape⟩

theorem lowerFamilies_prefix_congr {pool firstBooks secondBooks firstActions secondActions height : V}
    (books : ∀ beta ∈ height, beta ≠ 0 → value firstBooks beta = value secondBooks beta)
    (actions : ∀ beta ∈ height, beta ≠ 0 → value firstActions beta = value secondActions beta) :
    lowerFamilies pool firstBooks firstActions height = lowerFamilies pool secondBooks secondActions height := by
  apply mem_ext_iff.mpr
  intro point
  simp only [lowerFamilies, mem_functionGraphOver, automorphisms_books_congr books]
  constructor
  · rintro ⟨graph, graphIn, shape⟩
    exact ⟨graph, graphIn, (lowerFamily_prefix_congr actions) ▸ shape⟩
  · rintro ⟨graph, graphIn, shape⟩
    exact ⟨graph, graphIn, (lowerFamily_prefix_congr actions).symm ▸ shape⟩

theorem objectSupport_books_congr {pool firstBooks secondBooks height families object support : V}
    (books : ∀ beta ∈ height, beta ≠ 0 → value firstBooks beta = value secondBooks beta) :
    ObjectSupport pool firstBooks height families object support ↔
      ObjectSupport pool secondBooks height families object support := by
  unfold ObjectSupport
  rw [automorphisms_books_congr books]

theorem supported_prefix_congr {pool firstTypes secondTypes firstBooks secondBooks firstDecoders secondDecoders height families object : V}
    (types : ∀ beta ∈ height, beta ≠ 0 → value firstTypes beta = value secondTypes beta)
    (books : ∀ beta ∈ height, beta ≠ 0 → value firstBooks beta = value secondBooks beta)
    (decoders : ∀ beta ∈ height, value firstDecoders beta = value secondDecoders beta) :
    SupportedObject pool firstTypes firstBooks firstDecoders height families object ↔
      SupportedObject pool secondTypes secondBooks secondDecoders height families object := by
  simp only [SupportedObject, retained_prefix_congr types books decoders, objectSupport_books_congr books]

theorem stageObjects_prefix_congr {outer pool firstTypes secondTypes firstBooks secondBooks firstDecoders secondDecoders height families : V}
    (types : ∀ beta ∈ height, beta ≠ 0 → value firstTypes beta = value secondTypes beta)
    (books : ∀ beta ∈ height, beta ≠ 0 → value firstBooks beta = value secondBooks beta)
    (decoders : ∀ beta ∈ height, value firstDecoders beta = value secondDecoders beta) :
    stageObjects outer pool firstTypes firstBooks firstDecoders height families =
      stageObjects outer pool secondTypes secondBooks secondDecoders height families := by
  apply mem_ext_iff.mpr
  intro object
  simp only [mem_stageObjects, supported_prefix_congr types books decoders]

theorem stageActions_books_congr {pool firstBooks secondBooks height objects families : V}
    (books : ∀ beta ∈ height, beta ≠ 0 → value firstBooks beta = value secondBooks beta) :
    stageActions pool firstBooks height objects families = stageActions pool secondBooks height objects families := by
  unfold stageActions
  rw [automorphisms_books_congr books]

theorem stageActionLaws_books_congr {pool firstBooks secondBooks height objects actions : V}
    (books : ∀ beta ∈ height, beta ≠ 0 → value firstBooks beta = value secondBooks beta) :
    StageActionLaws pool firstBooks height objects actions ↔ StageActionLaws pool secondBooks height objects actions := by
  constructor
  · intro laws
    refine ⟨?_, laws.identity, ?_⟩
    · simpa only [automorphisms_books_congr books] using laws.permutations
    · simpa only [automorphisms_books_congr books] using laws.compose
  · intro laws
    refine ⟨?_, laws.identity, ?_⟩
    · simpa only [automorphisms_books_congr books] using laws.permutations
    · simpa only [automorphisms_books_congr books] using laws.compose

end OpenTuring.SetTheory.Supported
