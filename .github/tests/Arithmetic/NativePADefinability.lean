module
import OpenTuring.Arithmetic.NativePA.Definability

set_option warningAsError true in
assert_not_imported OpenTuring.ClassicalProof.Arithmetic.CertificateVerification
  OpenTuring.ClassicalProof.Arithmetic.Models OpenTuring.Arithmetic.Model.PA.Coding
  OpenTuring.RegisterMachine.ModelArithmetic OpenTuring.RegisterMachine.ModelReachability

open OpenTuring.Arithmetic.NativePA OpenTuring.FirstOrder
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.Arithmetic.Model

-- Every finite arity works without a PA-model assumption.
example {V : Type} [ORingStructure V] {n : Nat} :
    FFL.FirstOrder.Language.Definable ℒₒᵣ (fun _ : Fin n → V => True) := by
  let _ : PAStructure V := arithmeticStructure V
  exact definable_raw (FiniteDefinable.const True)

example {V : Type} [ORingStructure V] {n : Nat} (c : V) :
    FFL.FirstOrder.Language.DefinableFunction ℒₒᵣ (fun _ : Fin n → V => c) := by
  let _ : PAStructure V := arithmeticStructure V
  exact function_raw (FiniteDefinableFunction.const (⟨c⟩ : PAM V))
