module
public import OpenTuring.SetTheory.Supported.StageStep

/-! The supported-stage update remains definable when the pool, outer
bound, and previous history all vary together. This is the uniformity
needed to construct a family of towers indexed by their final height. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Uniform
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (outer pool history : V → V)
variable [ℒₛₑₜ-function₁[V] outer] [ℒₛₑₜ-function₁[V] pool] [ℒₛₑₜ-function₁[V] history]

theorem stageFamilies : ℒₛₑₜ-function₁[V]
    (fun context => StageConstruction.families (pool context) (history context)) := by
  let _ := StageRecord.codeHistory_defined (V := V)
  let _ := StageRecord.actionHistory_defined (V := V)
  exact Language.DefinableFunction₄.comp (F := lowerFamilies) (hF := lowerFamilies_defines.to_definable)
    (by definability) (by definability) (by definability) (by definability)

theorem stageObjects : ℒₛₑₜ-function₁[V]
    (fun context => StageConstruction.objects (outer context) (pool context) (history context)) := by
  let _ := StageRecord.typeHistory_defined (V := V)
  let _ := StageRecord.codeHistory_defined (V := V)
  let _ := StageRecord.decoderHistory_defined (V := V)
  let _ : ℒₛₑₜ-function₁[V] (fun context => StageRecord.typeHistory (history context)) := by definability
  let _ : ℒₛₑₜ-function₁[V] (fun context => StageRecord.codeHistory (history context)) := by definability
  let _ : ℒₛₑₜ-function₁[V] (fun context => StageRecord.decoderHistory (history context)) := by definability
  let _ : ℒₛₑₜ-function₁[V] (fun context => lh (history context)) := by definability
  let _ := stageFamilies pool history
  exact objects pool (fun context => StageRecord.typeHistory (history context))
    (fun context => StageRecord.codeHistory (history context))
    (fun context => StageRecord.decoderHistory (history context))
    (fun context => lh (history context))
    (fun context => StageConstruction.families (pool context) (history context)) outer

variable (level : V → V) [ℒₛₑₜ-function₁[V] level]

theorem stageNames : ℒₛₑₜ-function₁[V]
    (fun context => StageConstruction.nameSet level (outer context) (pool context) (history context)) := by
  let _ := StageRecord.codeHistory_defined (V := V)
  let _ := StageRecord.decoderHistory_defined (V := V)
  let _ : ℒₛₑₜ-function₁[V] (fun context => StageRecord.codeHistory (history context)) := by definability
  let _ : ℒₛₑₜ-function₁[V] (fun context => StageRecord.decoderHistory (history context)) := by definability
  let _ : ℒₛₑₜ-function₁[V] (fun context => lh (history context)) := by definability
  let _ : ℒₛₑₜ-function₁[V] (fun context => level (lh (history context))) := by definability
  let _ : ℒₛₑₜ-function₁[V] (fun context => level (succ (lh (history context)))) := by definability
  let _ := stageFamilies pool history
  let _ := stageObjects outer pool history
  exact names (fun context => level (lh (history context))) pool
    (fun context => StageRecord.codeHistory (history context))
    (fun context => StageRecord.decoderHistory (history context))
    (fun context => lh (history context))
    (fun context => StageConstruction.families (pool context) (history context))
    (fun context => StageConstruction.objects (outer context) (pool context) (history context))
    (fun context => level (succ (lh (history context))))

theorem stageDecoder : ℒₛₑₜ-function₁[V]
    (fun context => StageConstruction.decoderGraph level (outer context) (pool context) (history context)) := by
  let _ := StageRecord.codeHistory_defined (V := V)
  let _ := StageRecord.decoderHistory_defined (V := V)
  let _ : ℒₛₑₜ-function₁[V] (fun context => StageRecord.codeHistory (history context)) := by definability
  let _ : ℒₛₑₜ-function₁[V] (fun context => StageRecord.decoderHistory (history context)) := by definability
  let _ : ℒₛₑₜ-function₁[V] (fun context => lh (history context)) := by definability
  let _ : ℒₛₑₜ-function₁[V] (fun context => level (lh (history context))) := by definability
  let _ : ℒₛₑₜ-function₁[V] (fun context => level (succ (lh (history context)))) := by definability
  let _ := stageFamilies pool history
  let _ := stageObjects outer pool history
  exact namedDecoder (fun context => level (lh (history context))) pool
    (fun context => StageRecord.codeHistory (history context))
    (fun context => StageRecord.decoderHistory (history context))
    (fun context => lh (history context))
    (fun context => StageConstruction.families (pool context) (history context))
    (fun context => StageConstruction.objects (outer context) (pool context) (history context))
    (fun context => level (succ (lh (history context))))

theorem stageActions : ℒₛₑₜ-function₁[V]
    (fun context => StageConstruction.permutationGraphs (outer context) (pool context) (history context)) := by
  let _ := StageRecord.codeHistory_defined (V := V)
  exact Language.DefinableFunction₅.comp (F := Supported.stageActions) (hF := stageActions_defines.to_definable)
    (by definability) (by definability) (by definability) (stageObjects outer pool history) (stageFamilies pool history)

theorem properStage : ℒₛₑₜ-function₁[V]
    (fun context => StageConstruction.properStep level (outer context) (pool context) (history context)) :=
  Language.DefinableFunction₄.comp (F := StageRecord.make) (hF := StageRecord.make_defined)
    (stageObjects outer pool history) (stageNames outer pool history level)
    (stageDecoder outer pool history level) (stageActions outer pool history)

theorem rawStage : ℒₛₑₜ-function₁[V] (StageConstruction.rawStep : V → V) := by
  have atoms : ℒₛₑₜ-function₁[V] (Pool.atoms : V → V) := by
    have encoded : ℒₛₑₜ-relation[V] (fun output source => ∀ x, x ∈ output ↔ x ∈ source ∧ Pool.IsAtom x) := by
      let _ := Pool.isAtom_defined (V := V)
      definability
    exact encoded.of_iff fun values => by
      change values 0 = Pool.atoms (values 1) ↔ _
      rw [mem_ext_iff]
      simp only [Pool.mem_atoms]
  have decoder : ℒₛₑₜ-function₂[V] (rawDecoder : V → V → V) := by
    let _ := descriptorDomain_defines (V := V) |>.to_definable
    exact Language.DefinableFunction₁.comp
      (hF := functionGraphOver_defined rawValue rawValue_defined) (by definability)
  let _ := atoms
  let _ := decoder
  unfold StageConstruction.rawStep
  exact Language.DefinableFunction₄.comp (F := StageRecord.make) (hF := StageRecord.make_defined)
    atoms (Language.DefinableFunction.const ∅)
    (Language.DefinableFunction₂.comp (F := rawDecoder) (hF := decoder)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.const ∅))
    (Language.DefinableFunction.const ∅)

theorem stageStep : ℒₛₑₜ-function₁[V]
    (fun context => StageConstruction.step level (outer context) (pool context) (history context)) := by
  let _ := properStage outer pool history level
  let _ := rawStage (V := V)
  have encoded : ℒₛₑₜ-relation[V] (fun output context =>
      (lh (history context) = 0 ∧ output = StageConstruction.rawStep (pool context)) ∨
      (lh (history context) ≠ 0 ∧ output =
        StageConstruction.properStep level (outer context) (pool context) (history context))) := by definability
  exact encoded.of_iff fun values => by
    change values 0 = StageConstruction.step level (outer (values 1)) (pool (values 1)) (history (values 1)) ↔ _
    by_cases zero : lh (history (values 1)) = 0 <;> simp [StageConstruction.step,zero]

end OpenTuring.SetTheory.Supported.Uniform
