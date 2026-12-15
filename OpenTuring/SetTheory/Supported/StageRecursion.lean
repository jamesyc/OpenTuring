module
public import OpenTuring.SetTheory.Supported.StageStep
public import OpenTuring.SetTheory.Recursion.FoundationFunctionHistory

/-! One internal ordinal recursion constructs all supported-stage data.
The public histories are actual function graphs of its component values. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.StageConstruction
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.SetTheory.Replacement
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (level : V → V) [ℒₛₑₜ-function₁[V] level] (outer pool : V)

noncomputable def data : V → V := transfiniteRec (step level outer pool) (step_defined level outer pool)

theorem data_defined : ℒₛₑₜ-function₁[V] (data level outer pool) :=
  transfiniteRec_definable (step_defined level outer pool)

noncomputable def component (field : V → V) (defined : ℒₛₑₜ-function₁[V] field) (height : V) : V :=
  functionGraphOver height (fun index => field (data level outer pool index))
    (Language.DefinableFunction₁.comp (hF := defined) (data_defined level outer pool))

theorem component_defined (field : V → V) (defined : ℒₛₑₜ-function₁[V] field) :
    ℒₛₑₜ-function₁[V] (component level outer pool field defined) :=
  functionGraphOver_defined (fun index => field (data level outer pool index))
    (Language.DefinableFunction₁.comp (F := field) (hF := defined) (data_defined level outer pool))

theorem component_value (field : V → V) (defined : ℒₛₑₜ-function₁[V] field) {height index : V}
    (indexIn : index ∈ height) :
    value (component level outer pool field defined height) index = field (data level outer pool index) :=
  functionGraphOver_value _ _ _ indexIn

theorem component_prefix (field : V → V) (defined : ℒₛₑₜ-function₁[V] field) {before after : V}
    (included : before ⊆ after) : ∀ index ∈ before,
    value (component level outer pool field defined before) index =
      value (component level outer pool field defined after) index := by
  intro index indexIn
  rw [component_value level outer pool field defined indexIn,
    component_value level outer pool field defined (included index indexIn)]

noncomputable def types (height : V) : V := component level outer pool StageRecord.types StageRecord.types_defined height
noncomputable def books (height : V) : V := component level outer pool StageRecord.codes StageRecord.codes_defined height
noncomputable def decoders (height : V) : V := component level outer pool StageRecord.decoder StageRecord.decoder_defined height
noncomputable def actions (height : V) : V := component level outer pool StageRecord.actions StageRecord.actions_defined height

theorem types_defined : ℒₛₑₜ-function₁[V] (types level outer pool) :=
  component_defined level outer pool StageRecord.types StageRecord.types_defined
theorem books_defined : ℒₛₑₜ-function₁[V] (books level outer pool) :=
  component_defined level outer pool StageRecord.codes StageRecord.codes_defined
theorem decoders_defined : ℒₛₑₜ-function₁[V] (decoders level outer pool) :=
  component_defined level outer pool StageRecord.decoder StageRecord.decoder_defined
theorem actions_defined : ℒₛₑₜ-function₁[V] (actions level outer pool) :=
  component_defined level outer pool StageRecord.actions StageRecord.actions_defined

theorem types_value {height index : V} (indexIn : index ∈ height) :
    value (types level outer pool height) index = StageRecord.types (data level outer pool index) :=
  component_value level outer pool StageRecord.types StageRecord.types_defined indexIn
theorem books_value {height index : V} (indexIn : index ∈ height) :
    value (books level outer pool height) index = StageRecord.codes (data level outer pool index) :=
  component_value level outer pool StageRecord.codes StageRecord.codes_defined indexIn
theorem decoders_value {height index : V} (indexIn : index ∈ height) :
    value (decoders level outer pool height) index = StageRecord.decoder (data level outer pool index) :=
  component_value level outer pool StageRecord.decoder StageRecord.decoder_defined indexIn
theorem actions_value {height index : V} (indexIn : index ∈ height) :
    value (actions level outer pool height) index = StageRecord.actions (data level outer pool index) :=
  component_value level outer pool StageRecord.actions StageRecord.actions_defined indexIn

theorem represented_history (height : Ordinal V) :
    ∃ history, Seq history ∧ lh history = (height : V) ∧
      StageRecord.typeHistory history = types level outer pool height ∧
      StageRecord.codeHistory history = books level outer pool height ∧
      StageRecord.decoderHistory history = decoders level outer pool height ∧
      StageRecord.actionHistory history = actions level outer pool height ∧
      data level outer pool height = step level outer pool history := by
  obtain ⟨history, sequence, length, entries, computed⟩ :=
    transfiniteRec_history (step level outer pool) (step_defined level outer pool) height
  refine ⟨history, sequence, length, ?_, ?_, ?_, ?_, computed⟩
  · exact historyProjection_of_values StageRecord.types StageRecord.types_defined
      (data level outer pool) (data_defined level outer pool) length entries
  · exact historyProjection_of_values StageRecord.codes StageRecord.codes_defined
      (data level outer pool) (data_defined level outer pool) length entries
  · exact historyProjection_of_values StageRecord.decoder StageRecord.decoder_defined
      (data level outer pool) (data_defined level outer pool) length entries
  · exact historyProjection_of_values StageRecord.actions StageRecord.actions_defined
      (data level outer pool) (data_defined level outer pool) length entries

theorem data_zero : data level outer pool 0 = rawStep pool := by
  obtain ⟨history, _, length, _, _, _, _, computed⟩ := represented_history level outer pool (⟨0, IsOrdinal.zero⟩ : Ordinal V)
  exact computed.trans (step_zero level length)

noncomputable def properRecord (height typeGraph bookGraph decoderGraph actionGraph : V) : V :=
  let families := lowerFamilies pool bookGraph actionGraph height
  let objects := stageObjects outer pool typeGraph bookGraph decoderGraph height families
  StageRecord.make objects (names (level (succ height)) (level height) pool bookGraph decoderGraph height families objects)
    (namedDecoder (level (succ height)) (level height) pool bookGraph decoderGraph height families objects)
    (stageActions pool bookGraph height objects families)

theorem data_proper (height : Ordinal V) (proper : (height : V) ≠ 0) :
    data level outer pool height = properRecord level outer pool height
      (types level outer pool height) (books level outer pool height)
      (decoders level outer pool height) (actions level outer pool height) := by
  obtain ⟨history, _, length, typed, coded, decoded, acted, computed⟩ := represented_history level outer pool height
  rw [computed, step_proper level (fun zero => proper (length.symm.trans zero))]
  simp only [properStep, objects, families, nameSet, StageConstruction.decoderGraph, permutationGraphs,
    length, typed, coded, decoded, acted, properRecord]

end OpenTuring.SetTheory.Supported.StageConstruction
