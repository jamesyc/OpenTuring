module
public import OpenTuring.SetTheory.Graphs.FunctionGraphValues
public import Foundation.FirstOrder.SetTheory.Recursion.Seq

/-! Componentwise projection of a represented ordinal history. All
entries and bounds remain internal sets, including nonstandard lengths. -/
@[expose] public section
namespace OpenTuring.SetTheory.Graphs
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem functionGraphOver_defined (F : V → V) (defined : ℒₛₑₜ-function₁[V] F) :
    ℒₛₑₜ-function₁[V] (fun domain => functionGraphOver domain F defined) := by
  let _ := defined
  have encoded : ℒₛₑₜ-relation[V] (fun out domain => ∀ point, point ∈ out ↔
      ∃ index ∈ domain, point = (⟨index, F index⟩ₖ : V)) := by definability
  exact encoded.of_iff fun v => by
    change v 0 = functionGraphOver (v 1) F defined ↔ _
    rw [mem_ext_iff]
    simp only [mem_functionGraphOver]

theorem historyEntry_defined (F : V → V) (defined : ℒₛₑₜ-function₁[V] F) :
    ℒₛₑₜ-function₂[V] (fun history index => F (znth history index)) := by
  let _ := defined
  definability

noncomputable def historyProjection (F : V → V) (defined : ℒₛₑₜ-function₁[V] F) (history : V) : V :=
  parameterGraph (fun history index => F (znth history index)) (historyEntry_defined F defined) (lh history) history

theorem historyProjection_defined (F : V → V) (defined : ℒₛₑₜ-function₁[V] F) :
    ℒₛₑₜ-function₁[V] (historyProjection F defined) :=
  Language.DefinableFunction₂.comp (hF := parameterGraph_definable _ (historyEntry_defined F defined))
    (by definability) (Language.DefinableFunction.projection 0)

theorem mem_historyProjection (F : V → V) (defined : ℒₛₑₜ-function₁[V] F) (history point : V) :
    point ∈ historyProjection F defined history ↔
      ∃ index ∈ lh history, point = (⟨index, F (znth history index)⟩ₖ : V) :=
  mem_parameterGraph _ _ _ _ _

theorem historyProjection_value (F : V → V) (defined : ℒₛₑₜ-function₁[V] F) {history index : V}
    (indexIn : index ∈ lh history) :
    value (historyProjection F defined history) index = F (znth history index) :=
  parameterGraph_value _ _ _ _ indexIn

theorem historyProjection_congr (F : V → V) (defined : ℒₛₑₜ-function₁[V] F) {first second : V}
    (length : lh first = lh second) (entries : ∀ index ∈ lh first, znth first index = znth second index) :
    historyProjection F defined first = historyProjection F defined second := by
  apply mem_ext_iff.mpr
  intro point
  simp only [mem_historyProjection]
  constructor
  · rintro ⟨index, indexIn, shape⟩
    exact ⟨index, length ▸ indexIn, (entries index indexIn) ▸ shape⟩
  · rintro ⟨index, indexIn, shape⟩
    have before : index ∈ lh first := length.symm ▸ indexIn
    exact ⟨index, before, (entries index before).symm ▸ shape⟩

theorem historyProjection_of_values (F : V → V) (defined : ℒₛₑₜ-function₁[V] F)
    (R : V → V) (rDefined : ℒₛₑₜ-function₁[V] R) {history height : V}
    (length : lh history = height) (entries : ∀ index ∈ height, znth history index = R index) :
    historyProjection F defined history = functionGraphOver height (fun index => F (R index))
      (Language.DefinableFunction₁.comp (hF := defined) rDefined) := by
  apply mem_ext_iff.mpr
  intro point
  simp only [mem_historyProjection, mem_functionGraphOver, length]
  constructor
  · rintro ⟨index, indexIn, shape⟩
    exact ⟨index, indexIn, (entries index indexIn) ▸ shape⟩
  · rintro ⟨index, indexIn, shape⟩
    exact ⟨index, indexIn, (entries index indexIn).symm ▸ shape⟩

end OpenTuring.SetTheory.Graphs
