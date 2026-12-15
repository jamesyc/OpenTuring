module
public import OpenTuring.SetTheory.Graphs.HistoryProjection

/-! The four components of a supported stage are stored in one ordinary
host set. This coding is used only at the ordinal-recursion boundary. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.StageRecord
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def make (types codes decoder actions : V) : V := ⟨types, ⟨codes, ⟨decoder, actions⟩ₖ⟩ₖ⟩ₖ
noncomputable def types (record : V) : V := kpair.π₁ record
noncomputable def codes (record : V) : V := kpair.π₁ (kpair.π₂ record)
noncomputable def decoder (record : V) : V := kpair.π₁ (kpair.π₂ (kpair.π₂ record))
noncomputable def actions (record : V) : V := kpair.π₂ (kpair.π₂ (kpair.π₂ record))

@[simp] theorem types_make (t c d a : V) : types (make t c d a) = t := by simp [types, make]
@[simp] theorem codes_make (t c d a : V) : codes (make t c d a) = c := by simp [codes, make]
@[simp] theorem decoder_make (t c d a : V) : decoder (make t c d a) = d := by simp [decoder, make]
@[simp] theorem actions_make (t c d a : V) : actions (make t c d a) = a := by simp [actions, make]

theorem make_defined : ℒₛₑₜ-function₄[V] (make : V → V → V → V → V) := by unfold make; definability
theorem types_defined : ℒₛₑₜ-function₁[V] (types : V → V) := by unfold types; definability
theorem codes_defined : ℒₛₑₜ-function₁[V] (codes : V → V) := by unfold codes; definability
theorem decoder_defined : ℒₛₑₜ-function₁[V] (decoder : V → V) := by unfold decoder; definability
theorem actions_defined : ℒₛₑₜ-function₁[V] (actions : V → V) := by unfold actions; definability

noncomputable def typeHistory (history : V) : V := historyProjection types types_defined history
noncomputable def codeHistory (history : V) : V := historyProjection codes codes_defined history
noncomputable def decoderHistory (history : V) : V := historyProjection decoder decoder_defined history
noncomputable def actionHistory (history : V) : V := historyProjection actions actions_defined history

theorem typeHistory_defined : ℒₛₑₜ-function₁[V] (typeHistory : V → V) := historyProjection_defined types types_defined
theorem codeHistory_defined : ℒₛₑₜ-function₁[V] (codeHistory : V → V) := historyProjection_defined codes codes_defined
theorem decoderHistory_defined : ℒₛₑₜ-function₁[V] (decoderHistory : V → V) := historyProjection_defined decoder decoder_defined
theorem actionHistory_defined : ℒₛₑₜ-function₁[V] (actionHistory : V → V) := historyProjection_defined actions actions_defined

end OpenTuring.SetTheory.Supported.StageRecord
