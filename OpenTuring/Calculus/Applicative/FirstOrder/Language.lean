module
public import Foundation.FirstOrder.Tarski.Basic
public import OpenTuring.Calculus.Applicative.FirstOrder.Operations

/-! Finite first-order syntax for applicative congruences. The relation
symbol is a native predicate, rather than logical equality; in particular
the witness operation is not required to respect it. The extra base and
header operations carry no axioms in the core theory. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.FirstOrder
open FFL FFL.FirstOrder

inductive FunctionSymbol : Nat → Type where
  | tester : FunctionSymbol 0
  | substitution : FunctionSymbol 0
  | base : FunctionSymbol 0
  | constant : FunctionSymbol 1
  | header : FunctionSymbol 1
  | application : FunctionSymbol 2
  | argument : FunctionSymbol 2
  deriving DecidableEq

inductive RelationSymbol : Nat → Type where
  | related : RelationSymbol 2
  deriving DecidableEq

abbrev language : Language := ⟨FunctionSymbol,RelationSymbol⟩

@[instance_reducible] def structureOf {A : Type u} (s : Operations A) (R : A → A → Prop) :
    Tarski.Structure language A where
  func {arity} symbol values := match (show FunctionSymbol arity from symbol) with
    | .tester => s.tester
    | .substitution => s.substitution
    | .base => s.base
    | .constant => s.constant (values 0)
    | .header => s.header (values 0)
    | .application => s.app (values 0) (values 1)
    | .argument => s.argument (values 0) (values 1)
  rel {arity} symbol values := match (show RelationSymbol arity from symbol) with
    | .related => R (values 0) (values 1)

namespace Syntax
variable {ξ : Type*} {n : Nat}

def tester : Semiterm language ξ n := .func FunctionSymbol.tester ![]
def substitution : Semiterm language ξ n := .func FunctionSymbol.substitution ![]
def base : Semiterm language ξ n := .func FunctionSymbol.base ![]
def constant (x : Semiterm language ξ n) : Semiterm language ξ n :=
  .func FunctionSymbol.constant ![x]
def header (x : Semiterm language ξ n) : Semiterm language ξ n :=
  .func FunctionSymbol.header ![x]
def app (x y : Semiterm language ξ n) : Semiterm language ξ n :=
  .func FunctionSymbol.application ![x,y]
def argument (x y : Semiterm language ξ n) : Semiterm language ξ n :=
  .func FunctionSymbol.argument ![x,y]
def related (x y : Semiterm language ξ n) : Semiformula language ξ n :=
  .rel RelationSymbol.related ![x,y]
def test (x y : Semiterm language ξ n) : Semiterm language ξ n := app (app tester (constant x)) y
def eye : Semiterm language ξ n := test tester tester
def look (x y : Semiterm language ξ n) : Semiterm language ξ n :=
  test (app x (argument y x)) (app y (argument y x))

end Syntax
end OpenTuring.Calculus.Applicative.FirstOrder
