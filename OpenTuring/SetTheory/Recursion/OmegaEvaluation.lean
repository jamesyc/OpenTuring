module
public import OpenTuring.SetTheory.Recursion.OmegaDefinability
public import OpenTuring.SetTheory.Recursion.PositionedEvaluation

/-! A numeric decoder on the model's own arithmetic omega induces the
actual set-coded ordinal decoder used by positional recursion. Its decrease
condition is checked on every internal natural number, including externally
nonstandard ones. Nonnatural host objects are never recognized. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.Omega
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder OpenTuring.OmegaInterpretation
open PositionedEvaluation

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V

noncomputable def binaryDecoder (recognized : N → Prop) (first second : N → N)
    (recognizedDefined : ℒₒᵣ-predicate[N] recognized)
    (firstDefined : ℒₒᵣ-function₁[N] first) (secondDefined : ℒₒᵣ-function₁[N] second)
    (decreasing : ∀ code, recognized code → first code < code ∧ second code < code) : BinaryDecoder V where
  recognized code := code ∈ (ω : V) ∧ recognized (projectOmega code)
  first code := liftFunction (fun inputs => first (inputs 0)) ![code]
  second code := liftFunction (fun inputs => second (inputs 0)) ![code]
  recognized_defined := by
    exact (show ℒₛₑₜ-predicate[V] (fun code => code ∈ (ω : V)) from by definability).and
      (predicate_defined recognizedDefined)
  first_defined := liftFunction_defined firstDefined
  second_defined := liftFunction_defined secondDefined
  decreases := by
    intro code _ recognizedCode
    have bounds := decreasing (projectOmega code) recognizedCode.2
    have firstMember := (lt_iff_mem _ _).mp bounds.1
    have secondMember := (lt_iff_mem _ _).mp bounds.2
    simpa only [liftFunction,Matrix.cons_val_zero,project_value_of_mem recognizedCode.1] using
      And.intro firstMember secondMember

@[simp] theorem binaryDecoder_recognized_value
    (recognized : N → Prop) (first second : N → N)
    (recognizedDefined : ℒₒᵣ-predicate[N] recognized)
    (firstDefined : ℒₒᵣ-function₁[N] first) (secondDefined : ℒₒᵣ-function₁[N] second)
    (decreasing : ∀ code, recognized code → first code < code ∧ second code < code) (code : N) :
    (binaryDecoder recognized first second recognizedDefined firstDefined secondDefined decreasing).recognized code.val ↔
      recognized code := by
  simp only [binaryDecoder,model_mem_omega,project_value,true_and]

@[simp] theorem binaryDecoder_first_value
    (recognized : N → Prop) (first second : N → N)
    (recognizedDefined : ℒₒᵣ-predicate[N] recognized)
    (firstDefined : ℒₒᵣ-function₁[N] first) (secondDefined : ℒₒᵣ-function₁[N] second)
    (decreasing : ∀ code, recognized code → first code < code ∧ second code < code) (code : N) :
    (binaryDecoder recognized first second recognizedDefined firstDefined secondDefined decreasing).first code.val =
      (first code).val := by
  simp only [binaryDecoder,liftFunction,Matrix.cons_val_zero,project_value]

@[simp] theorem binaryDecoder_second_value
    (recognized : N → Prop) (first second : N → N)
    (recognizedDefined : ℒₒᵣ-predicate[N] recognized)
    (firstDefined : ℒₒᵣ-function₁[N] first) (secondDefined : ℒₒᵣ-function₁[N] second)
    (decreasing : ∀ code, recognized code → first code < code ∧ second code < code) (code : N) :
    (binaryDecoder recognized first second recognizedDefined firstDefined secondDefined decreasing).second code.val =
      (second code).val := by
  simp only [binaryDecoder,liftFunction,Matrix.cons_val_zero,project_value]

end OpenTuring.SetTheory.Recursion.Omega
