module
import OTAxiomCheck
import OpenTuring.Calculus.BinaryImplication.NativePA
import OpenTuring.Calculus.Applicative.FirstOrder.NumericalEvaluation

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.Theory.ZF.Axioms OpenTuring.RegisterMachine.Basic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.Calculus.Applicative.FirstOrder
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

example {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (s : Operations V) (graphs : OperationGraphs s) (R : V → V → Prop) :
    graphs.algebra.Compatible (structureOf s R) := graphs.compatible R

example {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (left right : V)
    (positive : 0 < left) :
    0 < OpenTuring.Calculus.BinaryImplication.NativePA.atom left right :=
  OpenTuring.Calculus.BinaryImplication.NativePA.atom_positive_left left right positive

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Calculus.BinaryImplication.NativePA.raw_atom,
  `OpenTuring.Calculus.BinaryImplication.NativePA.atom_defined,
  `OpenTuring.Calculus.BinaryImplication.NativePA.imp_defined,
  `OpenTuring.Calculus.Applicative.FirstOrder.OperationGraphs.algebra,
  `OpenTuring.Calculus.Applicative.FirstOrder.OperationGraphs.compatible]
