module
public import OpenTuring.SetTheory.Classes.RelativeConstructibleSyntax
public import OpenTuring.SetTheory.Coding.SetSatisfaction
public import OpenTuring.SetTheory.Recursion.UnionHierarchy
public import Foundation.FirstOrder.SetTheory.TransitiveClosure

/-! Definable subsets and relative constructible stages in Foundation models of ZF. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def DefinedSubset (x d : V) : Prop :=
  ∃ word, IsFormulaWord word ∧ ∃ index ∈ lh word, ∃ parameters,
    parameters ∈ tupleUniverse d ∧ nodeArity word index = succ (lh parameters) ∧
      ∀ a ∈ d, a ∈ x ↔ Satisfies d word index (parameters ⁀' a)

theorem definedSubset_defines :
    Defined (fun v : Fin 2 → V => DefinedSubset (v 0) (v 1)) definedSubsetDef :=
  .mk fun v => by
    simp [definedSubsetDef, DefinedSubset, formulaWord_defines.iff, tupleUniverse_defines.iff,
      arity_defines.iff, satisfies_defines.iff, lh.defined.iff, seqCons.defined.iff, succ.defined.iff, eq_comm]

noncomputable def definableSubsets (d : V) : V :=
  sep (℘ d) (DefinedSubset · d) (by
    let slots : Fin 2 → (Fin 1 → V) → V := ![fun v => v 0, fun _ => d]
    have each (i : Fin 2) : Language.DefinableFunction ℒₛₑₜ (slots i) := by
      have cases : i = 0 ∨ i = 1 := by omega
      rcases cases with rfl | rfl <;> dsimp [slots] <;> definability
    exact Language.Definable.substitution (f := slots) definedSubset_defines.to_definable each)

theorem mem_definableSubsets (x d : V) :
    x ∈ definableSubsets d ↔ x ⊆ d ∧ DefinedSubset x d := by
  rw [definableSubsets, mem_sep_iff, mem_power_iff]

theorem definableSubsets_defines :
    DefinedFunction (fun v : Fin 1 → V => definableSubsets (v 0)) definableSubsetsDef :=
  .mk fun v => by
    simp [definableSubsetsDef, definedSubset_defines.iff, ← mem_definableSubsets, mem_ext_iff]

noncomputable def relativeConstructibleStage (X α : V) : V :=
  (UnionHierarchy.construction definableSubsets definableSubsets_defines).result
    ![TransitiveClosure.transClosure ({X} : V)] α

theorem relativeConstructibleStage_defines :
    DefinedFunction (fun v : Fin 2 → V => relativeConstructibleStage (v 0) (v 1)) relativeConstructibleStageDef :=
  .mk fun v => by
    have formulaIdentity : transitiveClosureDef = TransitiveClosure.transClosure.dfn := rfl
    simp [relativeConstructibleStageDef, relativeConstructibleBlueprint, formulaIdentity, relativeConstructibleStage,
      (UnionHierarchy.construction definableSubsets (definableSubsets_defines (V := V))).result_defined_iff,
      TransitiveClosure.transClosure.defined.iff, singleton.defined.iff, Matrix.vec_single_eq_const]

def RelativeConstructible (X x : V) : Prop :=
  ∃ α, IsOrdinal α ∧ x ∈ relativeConstructibleStage X α

theorem relativeConstructible_defines :
    Defined (fun v : Fin 2 → V => RelativeConstructible (v 0) (v 1)) relativeConstructibleDef :=
  .mk fun v => by
    simp [relativeConstructibleDef, RelativeConstructible, IsOrdinal.defined.iff,
      relativeConstructibleStage_defines.iff]

end OpenTuring.SetTheory.Classes
