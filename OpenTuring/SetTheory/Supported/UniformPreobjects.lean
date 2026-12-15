module
public import OpenTuring.SetTheory.Supported.SupportedObjects

/-! Uniform definability when the stage parameters themselves are read
from an internal history. This is stronger than separate definability for
each externally fixed stage and is the interface needed by ordinal recursion. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported.Uniform

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions
open OpenTuring.SetTheory.Recursion.FiniteInverseChains
open OpenTuring.OmegaInterpretation (parity)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (P T B D H F O : V → V)
variable [ℒₛₑₜ-function₁[V] P] [ℒₛₑₜ-function₁[V] T] [ℒₛₑₜ-function₁[V] B]
  [ℒₛₑₜ-function₁[V] D] [ℒₛₑₜ-function₁[V] H] [ℒₛₑₜ-function₁[V] F] [ℒₛₑₜ-function₁[V] O]

theorem preobject : ℒₛₑₜ-relation[V] (fun context object => Preobject (P context) (T context) (H context) object) := by
  let _ := preobject_defined (V := V)
  definability

theorem inverse : ℒₛₑₜ-relation₃[V]
    (fun context source target => Inverse (P context) (T context) (B context) (D context) (H context) source target) := by
  apply Language.Definable.substitution (f := ![fun v : Fin 3 → V => P (v 0), fun v => T (v 0),
    fun v => B (v 0), fun v => D (v 0), fun v => H (v 0), fun v => v 1, fun v => v 2]) inverse_defines.to_definable
  simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  exact ⟨by definability, by definability, by definability, by definability, by definability,
    Language.DefinableFunction.projection _, Language.DefinableFunction.projection _, fun i => Fin.elim0 i⟩

theorem chain : ℒₛₑₜ-relation₄[V]
    (fun context state count graph => Chain (Inverse (P context) (T context) (B context) (D context) (H context))
      state count graph) := by
  have basic : Language.Definable ℒₛₑₜ (fun v : Fin 4 → V => v 2 ∈ (ω : V) ∧ Seq (v 3) ∧
      lh (v 3) = succ (v 2) ∧ znth (v 3) (v 2) = v 1) := by definability
  have terminal : Language.Definable ℒₛₑₜ (fun v : Fin 4 → V =>
      ∀ next, ¬Inverse (P (v 0)) (T (v 0)) (B (v 0)) (D (v 0)) (H (v 0)) (znth (v 3) 0) next) := by
    apply Language.Definable.all
    apply Language.Definable.not
    exact Language.DefinableRel₃.comp (hP := inverse P T B D H)
      (Language.DefinableFunction.projection 1) (by definability) (Language.DefinableFunction.projection 0)
  have steps : Language.Definable ℒₛₑₜ (fun v : Fin 4 → V => ∀ i ∈ v 2,
      Inverse (P (v 0)) (T (v 0)) (B (v 0)) (D (v 0)) (H (v 0))
        (znth (v 3) (succ i)) (znth (v 3) i)) := by
    apply Language.Definable.all
    apply Language.Definable.imp (by definability)
    exact Language.DefinableRel₃.comp (hP := inverse P T B D H)
      (Language.DefinableFunction.projection 1) (by definability) (by definability)
  exact (basic.and (terminal.and steps)).of_iff fun v => by simp only [chain_iff, and_assoc]

theorem hasDepth : ℒₛₑₜ-relation₃[V]
    (fun context state count => HasDepth (Inverse (P context) (T context) (B context) (D context) (H context)) state count) := by
  apply Language.Definable.exs
  exact Language.DefinableRel₄.comp (hP := chain P T B D H)
    (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 2)
    (Language.DefinableFunction.projection 3) (Language.DefinableFunction.projection 0)

theorem retained : ℒₛₑₜ-relation[V]
    (fun context object => Retained (P context) (T context) (B context) (D context) (H context) object) := by
  apply Language.Definable.and (preobject P T H)
  apply Language.Definable.exs
  exact (Language.DefinableRel₃.comp (hP := hasDepth P T B D H)
    (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 2)
    (Language.DefinableFunction.projection 0)).and (by definability)

theorem objectSupport : ℒₛₑₜ-relation₃[V]
    (fun context object points => ObjectSupport (P context) (B context) (H context) (F context) object points) := by
  let _ := automorphisms_defines (V := V) |>.to_definable
  let _ := movePreobject_defined (V := V)
  let _ := fixes_defined (V := V)
  unfold ObjectSupport Supports
  definability

theorem supported : ℒₛₑₜ-relation[V]
    (fun context object => SupportedObject (P context) (T context) (B context) (D context) (H context) (F context) object) := by
  let _ := internallyFinite_defined (V := V)
  let _ := tokens_defined (V := V)
  apply Language.Definable.and (retained P T B D H)
  apply Language.Definable.exs
  apply Language.Definable.and (by definability)
  apply Language.Definable.and (by definability)
  exact Language.DefinableRel₃.comp (hP := objectSupport P B H F)
    (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 2)
    (Language.DefinableFunction.projection 0)

theorem objects : ℒₛₑₜ-function₁[V]
    (fun context => stageObjects (O context) (P context) (T context) (B context) (D context) (H context) (F context)) := by
  have encoded : ℒₛₑₜ-relation[V] (fun out context => ∀ object, object ∈ out ↔ object ∈ O context ∧
      SupportedObject (P context) (T context) (B context) (D context) (H context) (F context) object) := by
    apply Language.Definable.all
    apply Language.Definable.biconditional (by definability)
    exact (show Language.Definable ℒₛₑₜ (fun v : Fin 3 → V => v 0 ∈ O (v 2)) by definability).and
      (Language.DefinableRel.comp (hP := supported P T B D H F)
        (Language.DefinableFunction.projection 2) (Language.DefinableFunction.projection 0))
  exact encoded.of_iff fun v => by
    change v 0 = stageObjects (O (v 1)) (P (v 1)) (T (v 1)) (B (v 1)) (D (v 1)) (H (v 1)) (F (v 1)) ↔ _
    rw [mem_ext_iff]
    simp only [mem_stageObjects]

end OpenTuring.SetTheory.Supported.Uniform
