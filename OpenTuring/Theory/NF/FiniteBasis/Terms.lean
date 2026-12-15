module
public import OpenTuring.Theory.NF.FiniteBasis.Comprehension
public import Foundation.FirstOrder.Tarski.Basic

/-! The finite NF operation language, independently of Cantorian sets and of
any machine. Terms reuse the library's existing scoped first-order syntax.
Their variable arity records the exact number of available parameters. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteBasis.Reified
open FFL FFL.FirstOrder

inductive FunctionSymbol : Nat → Type where
  | singleton : FunctionSymbol 1
  | unordered : FunctionSymbol 2
  | inter : FunctionSymbol 2
  | compl : FunctionSymbol 1
  | liftPair : FunctionSymbol 1
  | liftSecond : FunctionSymbol 1
  | liftFirst : FunctionSymbol 1
  | rightCylinder : FunctionSymbol 1
  | allSlice : FunctionSymbol 1
  | converse : FunctionSymbol 1
  | singletonClass : FunctionSymbol 0
  | subsetRelation : FunctionSymbol 0
  deriving DecidableEq

def language : Language := ⟨FunctionSymbol,fun _ => Empty⟩

abbrev Term (arity : Nat) := ClosedSemiterm language arity

def singleton {n : Nat} (a : Term n) : Term n := .func FunctionSymbol.singleton ![a]
def unordered {n : Nat} (a b : Term n) : Term n := .func FunctionSymbol.unordered ![a,b]
def inter {n : Nat} (a b : Term n) : Term n := .func FunctionSymbol.inter ![a,b]
def compl {n : Nat} (a : Term n) : Term n := .func FunctionSymbol.compl ![a]
def liftPair {n : Nat} (a : Term n) : Term n := .func FunctionSymbol.liftPair ![a]
def liftSecond {n : Nat} (a : Term n) : Term n := .func FunctionSymbol.liftSecond ![a]
def liftFirst {n : Nat} (a : Term n) : Term n := .func FunctionSymbol.liftFirst ![a]
def rightCylinder {n : Nat} (a : Term n) : Term n := .func FunctionSymbol.rightCylinder ![a]
def allSlice {n : Nat} (a : Term n) : Term n := .func FunctionSymbol.allSlice ![a]
def converse {n : Nat} (a : Term n) : Term n := .func FunctionSymbol.converse ![a]
def singletonClass {n : Nat} : Term n := .func FunctionSymbol.singletonClass ![]
def subsetRelation {n : Nat} : Term n := .func FunctionSymbol.subsetRelation ![]

@[instance_reducible] def structureOf {V : Type u} {E : V → V → Prop} (basis : FiniteBasis E) :
    Tarski.Structure language V where
  func {k} symbol values := match (show FunctionSymbol k from symbol) with
    | .singleton => basis.singleton (values 0)
    | .unordered => basis.unordered (values 0) (values 1)
    | .inter => basis.inter (values 0) (values 1)
    | .compl => basis.compl (values 0)
    | .liftPair => basis.liftPair (values 0)
    | .liftSecond => basis.liftSecond (values 0)
    | .liftFirst => basis.liftFirst (values 0)
    | .rightCylinder => basis.rightCylinder (values 0)
    | .allSlice => basis.allSlice (values 0)
    | .converse => basis.converse (values 0)
    | .singletonClass => basis.singletonClass
    | .subsetRelation => basis.subsetRelation
  rel {_} symbol _ := Empty.elim symbol

def eval {V : Type u} {E : V → V → Prop} (basis : FiniteBasis E) {n : Nat}
    (env : Fin n → V) (term : Term n) : V :=
  Semiterm.val (s := structureOf basis) env Empty.elim term

variable {V : Type u} {E : V → V → Prop} (basis : FiniteBasis E) {n : Nat}
  (env : Fin n → V)

@[simp] theorem eval_variable (i : Fin n) : eval basis env (.bvar i) = env i := rfl
@[simp] theorem eval_singleton (a : Term n) :
    eval basis env (singleton a) = basis.singleton (eval basis env a) := rfl
@[simp] theorem eval_unordered (a b : Term n) :
    eval basis env (unordered a b) = basis.unordered (eval basis env a) (eval basis env b) := rfl
@[simp] theorem eval_inter (a b : Term n) :
    eval basis env (inter a b) = basis.inter (eval basis env a) (eval basis env b) := rfl
@[simp] theorem eval_compl (a : Term n) :
    eval basis env (compl a) = basis.compl (eval basis env a) := rfl
@[simp] theorem eval_liftPair (a : Term n) :
    eval basis env (liftPair a) = basis.liftPair (eval basis env a) := rfl
@[simp] theorem eval_liftSecond (a : Term n) :
    eval basis env (liftSecond a) = basis.liftSecond (eval basis env a) := rfl
@[simp] theorem eval_liftFirst (a : Term n) :
    eval basis env (liftFirst a) = basis.liftFirst (eval basis env a) := rfl
@[simp] theorem eval_rightCylinder (a : Term n) :
    eval basis env (rightCylinder a) = basis.rightCylinder (eval basis env a) := rfl
@[simp] theorem eval_allSlice (a : Term n) :
    eval basis env (allSlice a) = basis.allSlice (eval basis env a) := rfl
@[simp] theorem eval_converse (a : Term n) :
    eval basis env (converse a) = basis.converse (eval basis env a) := rfl
@[simp] theorem eval_singletonClass : eval basis env singletonClass = basis.singletonClass := rfl
@[simp] theorem eval_subsetRelation : eval basis env subsetRelation = basis.subsetRelation := rfl

end OpenTuring.Theory.NF.FiniteBasis.Reified
