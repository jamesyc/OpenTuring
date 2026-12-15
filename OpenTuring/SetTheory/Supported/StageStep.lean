module
public import OpenTuring.SetTheory.Supported.StageRecords
public import OpenTuring.SetTheory.Supported.UniformNames
public import OpenTuring.SetTheory.Supported.InducedActions
public import OpenTuring.SetTheory.Supported.Decoding

/-! The actual ordinal-recursion step for the supported construction.
It stores the next type, names, decoder, and permutation family together;
all four are computed from the represented preceding history. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.StageConstruction
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def families (pool history : V) : V :=
  lowerFamilies pool (StageRecord.codeHistory history) (StageRecord.actionHistory history) (lh history)

theorem families_defined (pool : V) : ℒₛₑₜ-function₁[V] (families pool) :=
  Language.DefinableFunction₄.comp (F := lowerFamilies) (hF := lowerFamilies_defines.to_definable)
    (Language.DefinableFunction.const pool) StageRecord.codeHistory_defined StageRecord.actionHistory_defined (by definability)

noncomputable def objects (outer pool history : V) : V :=
  stageObjects outer pool (StageRecord.typeHistory history) (StageRecord.codeHistory history)
    (StageRecord.decoderHistory history) (lh history) (families pool history)

theorem objects_defined (outer pool : V) : ℒₛₑₜ-function₁[V] (objects outer pool) := by
  let _ := StageRecord.typeHistory_defined (V := V)
  let _ := StageRecord.codeHistory_defined (V := V)
  let _ := StageRecord.decoderHistory_defined (V := V)
  let _ := families_defined pool
  exact Uniform.objects (fun _ => pool) StageRecord.typeHistory StageRecord.codeHistory StageRecord.decoderHistory
    lh (families pool) (fun _ => outer)

variable (level : V → V) [ℒₛₑₜ-function₁[V] level]

noncomputable def nameSet (outer pool history : V) : V :=
  names (level (succ (lh history))) (level (lh history)) pool (StageRecord.codeHistory history)
    (StageRecord.decoderHistory history) (lh history) (families pool history) (objects outer pool history)

noncomputable def decoderGraph (outer pool history : V) : V :=
  namedDecoder (level (succ (lh history))) (level (lh history)) pool (StageRecord.codeHistory history)
    (StageRecord.decoderHistory history) (lh history) (families pool history) (objects outer pool history)

theorem nameSet_defined (outer pool : V) : ℒₛₑₜ-function₁[V] (nameSet level outer pool) := by
  let _ : ℒₛₑₜ-function₁[V] (fun h => level (lh h)) := by definability
  let _ : ℒₛₑₜ-function₁[V] (fun h => level (succ (lh h))) := by definability
  let _ := StageRecord.codeHistory_defined (V := V)
  let _ := StageRecord.decoderHistory_defined (V := V)
  let _ := families_defined pool
  let _ := objects_defined outer pool
  exact Uniform.names (fun h => level (lh h)) (fun _ => pool) StageRecord.codeHistory StageRecord.decoderHistory
    lh (families pool) (objects outer pool) (fun h => level (succ (lh h)))

theorem decoderGraph_defined (outer pool : V) : ℒₛₑₜ-function₁[V] (decoderGraph level outer pool) := by
  let _ : ℒₛₑₜ-function₁[V] (fun h => level (lh h)) := by definability
  let _ : ℒₛₑₜ-function₁[V] (fun h => level (succ (lh h))) := by definability
  let _ := StageRecord.codeHistory_defined (V := V)
  let _ := StageRecord.decoderHistory_defined (V := V)
  let _ := families_defined pool
  let _ := objects_defined outer pool
  exact Uniform.namedDecoder (fun h => level (lh h)) (fun _ => pool) StageRecord.codeHistory StageRecord.decoderHistory
    lh (families pool) (objects outer pool) (fun h => level (succ (lh h)))

noncomputable def permutationGraphs (outer pool history : V) : V :=
  stageActions pool (StageRecord.codeHistory history) (lh history) (objects outer pool history) (families pool history)

theorem permutationGraphs_defined (outer pool : V) : ℒₛₑₜ-function₁[V] (permutationGraphs outer pool) :=
  Language.DefinableFunction₅.comp (F := stageActions) (hF := stageActions_defines.to_definable)
    (Language.DefinableFunction.const pool) StageRecord.codeHistory_defined (by definability)
    (objects_defined outer pool) (families_defined pool)

noncomputable def properStep (outer pool history : V) : V :=
  StageRecord.make (objects outer pool history) (nameSet level outer pool history)
    (decoderGraph level outer pool history) (permutationGraphs outer pool history)

theorem properStep_defined (outer pool : V) : ℒₛₑₜ-function₁[V] (properStep level outer pool) :=
  Language.DefinableFunction₄.comp (F := StageRecord.make) (hF := StageRecord.make_defined)
    (objects_defined outer pool) (nameSet_defined level outer pool)
    (decoderGraph_defined level outer pool) (permutationGraphs_defined outer pool)

noncomputable def rawStep (pool : V) : V := StageRecord.make (Pool.atoms pool) ∅ (rawDecoder pool ∅) ∅

noncomputable def step (outer pool history : V) : V := by
  classical
  exact if lh history = 0 then rawStep pool else properStep level outer pool history

theorem step_defined (outer pool : V) : ℒₛₑₜ-function₁[V] (step level outer pool) := by
  let _ := properStep_defined level outer pool
  have encoded : ℒₛₑₜ-relation[V] (fun out history =>
      (lh history = 0 ∧ out = rawStep pool) ∨ (lh history ≠ 0 ∧ out = properStep level outer pool history)) := by
    definability
  exact encoded.of_iff fun v => by
    change v 0 = step level outer pool (v 1) ↔ _
    by_cases zero : lh (v 1) = 0 <;> simp [step, zero]

theorem step_zero {outer pool history : V} (zero : lh history = 0) :
    step level outer pool history = rawStep pool := by simp only [step, zero, ite_true]

theorem step_proper {outer pool history : V} (proper : lh history ≠ 0) :
    step level outer pool history = properStep level outer pool history := by simp only [step, proper, ite_false]

end OpenTuring.SetTheory.Supported.StageConstruction
