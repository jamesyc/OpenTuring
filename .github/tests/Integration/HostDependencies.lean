module
import Mathlib.ModelTheory.Syntax
import Foundation.FirstOrder.SetTheory.Basic.Model
import OpenTuring.Arithmetic.Model.Language

/-! The consuming Lake project declares Foundation and mathlib before OpenTuring.
This checks coexistence of the exact supported provider snapshots. -/

open OpenTuring.Arithmetic.Model

example : L_arith.BoundedFormula Empty 0 :=
  eqFA (numTerm 2) (tAdd (tSucc tZero) tZero)
