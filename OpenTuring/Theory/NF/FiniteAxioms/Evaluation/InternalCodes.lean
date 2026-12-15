module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.Codes
public import OpenTuring.SetTheory.Recursion.OmegaEvaluation

/-! The actual polynomial term decoder, lifted from the host's full omega
to the represented ordinal evaluator. The fixed vocabulary has 32 symbols;
the argument codes themselves range over arbitrary internal naturals. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalCodes
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder OpenTuring.OmegaInterpretation
open OpenTuring.SetTheory.Recursion
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V

theorem recognized_arithmetic_defined : ℒₒᵣ-predicate[N] Codes.recognized :=
  (show ℒₒᵣ-predicate[N] Codes.recognized via Codes.recognizedDef.val from
    ⟨Codes.recognized_defined.defined⟩).to_definable

theorem first_arithmetic_defined : ℒₒᵣ-function₁[N] Codes.first :=
  (show ℒₒᵣ-function₁[N] Codes.first via Codes.firstDef.val from
    ⟨Codes.first_defined.defined⟩).to_definable

theorem second_arithmetic_defined : ℒₒᵣ-function₁[N] Codes.second :=
  (show ℒₒᵣ-function₁[N] Codes.second via Codes.secondDef.val from
    ⟨Codes.second_defined.defined⟩).to_definable

theorem symbol_arithmetic_defined : ℒₒᵣ-function₁[N] Codes.symbol :=
  (show ℒₒᵣ-function₁[N] Codes.symbol via Codes.symbolDef.val from
    ⟨Codes.symbol_defined.defined⟩).to_definable

noncomputable def decoder : PositionedEvaluation.BinaryDecoder V :=
  Omega.binaryDecoder Codes.recognized Codes.first Codes.second
    recognized_arithmetic_defined first_arithmetic_defined second_arithmetic_defined
    (fun _ yes => ⟨Codes.first_lt yes,Codes.second_lt yes⟩)

noncomputable def symbol (code : V) : V :=
  Omega.liftFunction (fun inputs => Codes.symbol (inputs 0)) ![code]

theorem symbol_defined : ℒₛₑₜ-function₁[V] symbol :=
  Omega.liftFunction_defined symbol_arithmetic_defined

@[simp] theorem recognized_value (code : N) : decoder.recognized code.val ↔ Codes.recognized code :=
  Omega.binaryDecoder_recognized_value _ _ _ _ _ _ _ _

@[simp] theorem first_value (code : N) : decoder.first code.val = (Codes.first code).val :=
  Omega.binaryDecoder_first_value _ _ _ _ _ _ _ _

@[simp] theorem second_value (code : N) : decoder.second code.val = (Codes.second code).val :=
  Omega.binaryDecoder_second_value _ _ _ _ _ _ _ _

@[simp] theorem symbol_value (code : N) : symbol code.val = (Codes.symbol code).val := by
  simp only [symbol,Omega.liftFunction,Matrix.cons_val_zero,Omega.project_value]

theorem recognized_natural {code : V} (recognized : decoder.recognized code) : code ∈ (ω : V) :=
  recognized.1

theorem symbol_finite {code : V} (recognized : decoder.recognized code) :
    ∃ tag : Fin 32, symbol code = ((tag.val : N)).val := by
  obtain ⟨tag,same,_⟩ := Codes.decompose recognized.2
  exact ⟨tag,congrArg DirectTranslation.Model.val same⟩

@[simp] theorem recognized_binary (tag : Fin 32) (first second : N) :
    decoder.recognized (Numerical.binaryValue tag first second).val :=
  (recognized_value _).mpr (Codes.recognized_binary tag first second)

@[simp] theorem first_binary (tag : Fin 32) (first second : N) :
    decoder.first (Numerical.binaryValue tag first second).val = first.val := by
  rw [first_value,Codes.first_binary]

@[simp] theorem second_binary (tag : Fin 32) (first second : N) :
    decoder.second (Numerical.binaryValue tag first second).val = second.val := by
  rw [second_value,Codes.second_binary]

@[simp] theorem symbol_binary (tag : Fin 32) (first second : N) :
    symbol (Numerical.binaryValue tag first second).val = ((tag.val : N)).val := by
  rw [symbol_value,Codes.symbol_binary]

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalCodes
