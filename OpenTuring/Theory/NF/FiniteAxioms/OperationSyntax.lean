module
public import OpenTuring.Theory.NF.FiniteAxioms.Syntax

/-! Scoped native terms for the elementary operations of the finite NF basis.
This syntax layer has no quotient model or comprehension dependency. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.OperationSyntax
open FFL FFL.FirstOrder

variable {ξ : Type u} {n : Nat}

def zero : Semiterm language ξ n := .func FunctionSymbol.zero ![]
def binary (i : Fin 32) (a b : Semiterm language ξ n) : Semiterm language ξ n :=
  .func (FunctionSymbol.binary i) ![a,b]
def singleton (a : Semiterm language ξ n) := binary OperationTag.singleton a zero
def unordered (a b : Semiterm language ξ n) := binary OperationTag.unordered a b
def pair (a b : Semiterm language ξ n) := unordered (singleton a) (unordered a b)
def inter (a b : Semiterm language ξ n) := binary OperationTag.inter a b
def compl (a : Semiterm language ξ n) := binary OperationTag.compl a zero
def liftPair (a : Semiterm language ξ n) := binary OperationTag.liftPair a zero
def liftSecond (a : Semiterm language ξ n) := binary OperationTag.liftSecond a zero
def liftFirst (a : Semiterm language ξ n) := binary OperationTag.liftFirst a zero
def rightCylinder (a : Semiterm language ξ n) := binary OperationTag.rightCylinder a zero
def allSlice (a : Semiterm language ξ n) := binary OperationTag.allSlice a zero
def converse (a : Semiterm language ξ n) := binary OperationTag.converse a zero
def singletonClass : Semiterm language ξ n := binary OperationTag.singletonClass zero zero
def subsetRelation : Semiterm language ξ n := binary OperationTag.subsetRelation zero zero
def emptySet : Semiterm language ξ n := inter singletonClass (compl singletonClass)
def universal : Semiterm language ξ n := compl emptySet
def difference (a b : Semiterm language ξ n) := inter a (compl b)
def union (a b : Semiterm language ξ n) := compl (inter (compl a) (compl b))
def pairs : Semiterm language ξ n := rightCylinder universal
def reverse (r : Semiterm language ξ n) := inter (converse r) pairs
def product (x y : Semiterm language ξ n) := inter (reverse (rightCylinder x)) (rightCylinder y)
def relationLift (r : Semiterm language ξ n) := inter (liftPair r) (product singletonClass singletonClass)
def range (r : Semiterm language ξ n) := compl (allSlice (compl (relationLift r)))
def domain (r : Semiterm language ξ n) := range (reverse r)
def singletons (x : Semiterm language ξ n) := range (relationLift (rightCylinder x))
def desingletons (x : Semiterm language ξ n) := allSlice (rightCylinder x)
def identity : Semiterm language ξ n := inter (inter subsetRelation pairs) (reverse subsetRelation)
def membershipRelation : Semiterm language ξ n := inter subsetRelation (product singletonClass universal)
def triples : Semiterm language ξ n := product (singletons singletonClass) pairs
def secondLift (r : Semiterm language ξ n) := inter (liftSecond r) triples
def firstLift (r : Semiterm language ξ n) := inter (liftFirst r) triples
def compose (r s : Semiterm language ξ n) := range (inter (firstLift (reverse r)) (secondLift s))

end OpenTuring.Theory.NF.FiniteAxioms.OperationSyntax
