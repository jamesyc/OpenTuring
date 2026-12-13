module
public import OpenTuring.Theory.I0.Witness

/-! Calibration of the encoded proper-ultrapower presentation in a Foundation
model of ZF. The class map is the relation MapAt; only its restrictions
to sets are required to be sets in the model. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.SetTheory.Classes

variable (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def HasProperUltrapower : Prop := ∃ height κ lower X U graph : V, Witness height κ lower X U graph

theorem models_properUltrapower_iff : V↓[ℒₛₑₜ] ⊧ properUltrapowerSentence ↔ HasProperUltrapower V :=
  models_iff_witness

/-- Totality of the class map and its critical-point movement follow
from coherent elementary restrictions to the constructible stages. -/
theorem HasProperUltrapower.class_map (h : HasProperUltrapower V) :
    ∃ X U κ : V, (∀ x, RelativeConstructible X x →
      ∃! y, RelativeConstructible X y ∧ MapAt X U x y) ∧
      (∃ y, y ≠ κ ∧ MapAt X U κ y) ∧ ∀ i ∈ κ, MapAt X U i i := by
  obtain ⟨_, κ, _, X, U, _, w⟩ := h
  obtain ⟨y, _, moved, image⟩ := w.critical_image
  exact ⟨X, U, κ, fun _ hx => w.class_image hx, ⟨y, moved, image⟩, w.fixesBelow⟩

end OpenTuring.Theory.I0
