module
import OTAxiomCheck
import OpenTuring.Calculus.Applicative.InternalSplitting.Tables

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.SetTheory.Cantorian.Basic OpenTuring.Theory.ZF.Axioms
  OpenTuring.RegisterMachine.Basic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Calculus.Applicative OpenTuring.Calculus.Applicative.InternalSplitting
open NumericalSignature

example {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (s : NumericalSignature V) (base : V → V → Prop) (defined : ℒₒᵣ-relation base)
    (congruence : Splitting.Congruence s.positiveSignature (fun x y => base x.val y.val))
    (laws : Splitting.PositiveLaws s.positiveSignature (fun x y => base x.val y.val))
    (proper : Splitting.Proper (fun x y : Positive (V := V) => base x.val y.val))
    (requests : V) (positive : ∀ pair ∈ requests, 0 < π₁ pair ∧ 0 < π₂ pair) :
    ∃ testers : V, s.Good base testers ∧
      ∀ pair ∈ requests, s.Resolved base testers (π₁ pair) (π₂ pair) :=
  s.finite_split defined congruence laws proper requests positive

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Calculus.Applicative.InternalSplitting.wrap_definable,
  `OpenTuring.Calculus.Applicative.InternalSplitting.wrap_append_one,
  `OpenTuring.Calculus.Applicative.InternalSplitting.wrap_positive,
  `OpenTuring.Calculus.Applicative.InternalSplitting.NumericalSignature.relationFamily_definable,
  `OpenTuring.Calculus.Applicative.InternalSplitting.NumericalSignature.relationFamily_append,
  `OpenTuring.Calculus.Applicative.InternalSplitting.NumericalSignature.good_definable,
  `OpenTuring.Calculus.Applicative.InternalSplitting.NumericalSignature.Good.split_step,
  `OpenTuring.Calculus.Applicative.InternalSplitting.NumericalSignature.Good.separate,
  `OpenTuring.Calculus.Applicative.InternalSplitting.NumericalSignature.finite_split,
  `OpenTuring.Calculus.Applicative.InternalSplitting.NumericalSignature.finite_table,
  `OpenTuring.ArithmeticModel.bounded_comprehension,
  `OpenTuring.ArithmeticModel.finite_comprehension]
