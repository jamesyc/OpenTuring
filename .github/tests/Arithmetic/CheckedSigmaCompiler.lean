module
import OpenTuring.Arithmetic.SigmaTranslation

set_option warningAsError true

open OpenTuring.Arithmetic.Syntax
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Logic.FirstOrder

example {n : Nat} (φ : ArithmeticSemisentence n)
    (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) : (compileSigma φ h).bound n :=
  (compileSigma_correct φ h).1

-- The unchecked syntax alone is not an accepted compilation request.
example : SigmaFormula := by
  fail_if_success exact compileSigma (n := 0) (.all .verum)
  exact .atom .zero .zero true true
