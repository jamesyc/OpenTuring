module
import OTAxiomCheck
import OpenTuring.SetTheory.Recursion.LocalEvaluationLocality
import OpenTuring.SetTheory.Recursion.LocalEvaluationTyping
import OpenTuring.SetTheory.Recursion.FiniteSelectors

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.SetTheory.Cantorian.Basic OpenTuring.SetTheory.Supported.Tower
  OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Recursion.Omega.liftFunction_defined,
  `OpenTuring.SetTheory.Recursion.Omega.exists_defined,
  `OpenTuring.SetTheory.Recursion.NaturalOffsets.shift_in_window,
  `OpenTuring.SetTheory.Recursion.NaturalWindows.Agree.shifted,
  `OpenTuring.SetTheory.Recursion.NaturalWindows.Agree.symm,
  `OpenTuring.SetTheory.Recursion.Neighborhoods.graph_defined,
  `OpenTuring.SetTheory.Recursion.Neighborhoods.graph_agrees,
  `OpenTuring.SetTheory.Recursion.FiniteSelectors.dispatch_defined,
  `OpenTuring.SetTheory.Recursion.FiniteSelectors.dispatch_value,
  `OpenTuring.SetTheory.Recursion.LocalEvaluation.eval_local,
  `OpenTuring.SetTheory.Recursion.LocalEvaluation.eval_mem]

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open OpenTuring.SetTheory.Recursion
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- This consumer supplies concrete local operations and a one-symbol
zero-displacement vocabulary. Codes still range over the entire internal
omega, and the theorem constructs the recursion comparison. -/
example (decoder : PositionedEvaluation.BinaryDecoder V) (left right : V)
    (code center other : arithmeticTranslation.Model V)
    (agreement : NaturalWindows.Agree left right (code+1) center other) :
    let localAlgebra : LocalEvaluation.LocalAlgebra V :=
      ⟨id,fun _ _ first _ => first,Language.DefinableFunction.projection 0,
        Language.DefinableFunction.projection 2⟩
    let actual := LocalEvaluation.algebra localAlgebra [0] (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0)
      (fun _ : V => 0) (Language.DefinableFunction.const 0)
    PositionedEvaluation.eval decoder actual left code.val center.val =
      PositionedEvaluation.eval decoder actual right code.val other.val := by
  dsimp only
  apply LocalEvaluation.eval_local (width := 1) decoder
  · intro _ _
    exact ⟨0,rfl⟩
  · intro _
    decide
  · intro _
    decide
  · intro slot
    have only : slot = 0 := Fin.eq_zero slot
    subst slot
    decide
  · simpa only [LocalWindows.radius,Nat.cast_one,one_mul] using agreement
