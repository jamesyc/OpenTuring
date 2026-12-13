module
public import OpenTuring.SetTheory.Omega.ProofTransport
public import OpenTuring.Arithmetic.Interpretation.StandardSemantics
public import OpenTuring.Arithmetic.Interpretation.SetModelFacts

/-! A total arithmetic interpretation on a ZF model. It sends a natural number to
itself and every other set to zero, so all sets can serve as representatives. -/
@[expose] public section
namespace OpenTuring.OmegaInterpretation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Interpretation

def numberValueDef : SetTheorySemisentence 2 :=
  “y x. (!domain x ∧ y = x) ∨ (¬!domain x ∧ !isEmpty y)”

def omegaReader : Interp ℒₛₑₜ where
  mark := isEmpty
  dom := “e x. ⊤”
  eq := “e x y. ∃ u v, !numberValueDef u x ∧ !numberValueDef v y ∧ u = v”
  lt := “e x y. ∃ u v, !numberValueDef u x ∧ !numberValueDef v y ∧ u ∈ v”
  zero := “e x. ∃ u, !numberValueDef u x ∧ !isEmpty u”
  one := “e x. ∃ u z, !isEmpty z ∧ !numberValueDef u x ∧ !succGraph u z”
  add := “e a b y. ∃ u v w, !numberValueDef u a ∧ !numberValueDef v b ∧ !numberValueDef w y ∧ !addGraph w v u”
  mul := “e a b y. ∃ u v w, !numberValueDef u a ∧ !numberValueDef v b ∧ !numberValueDef w y ∧ !mulGraph w v u”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "A" => arithmeticTranslation.Model V

noncomputable def projectOmega (x : V) : A := by
  classical
  exact if h : x ∈ (ω : V) then ⟨x, (domain_eval ![x]).mpr h⟩ else 0

theorem projectOmega_surjective : Function.Surjective (projectOmega (V := V)) := by
  intro x
  refine ⟨x.val, ?_⟩
  unfold projectOmega
  rw [dite_eq_left (model_mem_omega x)]

theorem numberValue_defines :
    DefinedFunction (fun v : Fin 1 → V => (projectOmega (v 0)).val) numberValueDef := by
  refine .mk fun v => ?_
  have empty : Defined (fun e : Fin 1 → V => e 0 = ∅) isEmpty := .mk zero_eval
  have natural : Defined (fun e : Fin 1 → V => e 0 ∈ (ω : V)) domain := .mk domain_eval
  classical
  by_cases h : v 1 ∈ (ω : V) <;>
    simp [numberValueDef, natural.iff, empty.iff, projectOmega, h, val_zero, zero_def]

attribute [local irreducible] numberValueDef

theorem omegaReader_reads (e : V) : Reads omegaReader e projectOmega := by
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty := .mk zero_eval
  refine ⟨projectOmega_surjective, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [omegaReader]
  · intro x y
    simp [omegaReader, numberValue_defines.iff]
  · intro x y
    simp [omegaReader, numberValue_defines.iff]
  · intro x
    simp [omegaReader, numberValue_defines.iff, empty.iff]
    rw [← model_zero_value (V := V)]
    exact ⟨DirectTranslation.Model.ext, congrArg DirectTranslation.Model.val⟩
  · intro x
    simp [omegaReader, numberValue_defines.iff, empty.iff]
    rw [← model_one_value (V := V)]
    exact ⟨DirectTranslation.Model.ext, congrArg DirectTranslation.Model.val⟩
  · intro a b y
    simp [omegaReader, numberValue_defines.iff, add_graph_defined.iff, eq_comm]
    rw [← val_add]
    exact ⟨fun h => DirectTranslation.Model.ext h.symm, fun h => congrArg DirectTranslation.Model.val h.symm⟩
  · intro a b y
    simp [omegaReader, numberValue_defines.iff, mul_graph_defined.iff, eq_comm]
    rw [← val_mul]
    exact ⟨fun h => DirectTranslation.Model.ext h.symm, fun h => congrArg DirectTranslation.Model.val h.symm⟩


theorem omegaReader_facts (T : SetTheory) [𝗭𝗙 ⪯ T] : InterpFacts omegaReader T := by
  letI : 𝗘𝗤 ℒₛₑₜ ⪯ T := Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙) inferInstance
  apply facts_of_total_readings
  intro V _ _ model
  letI : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := models_of_subtheory (U := T) model
  exact ⟨arithmeticTranslation.Model V,inferInstance,projectOmega,omegaReader_reads⟩

end OpenTuring.OmegaInterpretation
