module
public import OpenTuring.Theory.NF.FiniteAxioms.Core
public import Foundation.FirstOrder.Tarski.Basic

/-! The literal forty first-order clauses, in Foundation's existing syntax.
There is one constant, thirty-two binary function symbols, and two native
binary predicates. Neither predicate is declared logical equality. The
four-variable universal closure also covers clauses using fewer variables.
-/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
open FFL FFL.FirstOrder

inductive FunctionSymbol : Nat → Type where
  | zero : FunctionSymbol 0
  | binary : Fin 32 → FunctionSymbol 2
  deriving DecidableEq

inductive RelationSymbol : Nat → Type where
  | equal : RelationSymbol 2
  | member : RelationSymbol 2
  deriving DecidableEq

abbrev language : Language := ⟨FunctionSymbol,RelationSymbol⟩

@[instance_reducible] def structureOf {A : Type u} (s : Signature A) : Tarski.Structure language A where
  func {k} symbol values := match (show FunctionSymbol k from symbol) with
    | .zero => s.zero
    | .binary i => s.function i (values 0) (values 1)
  rel {k} symbol values := match (show RelationSymbol k from symbol) with
    | .equal => s.equal (values 0) (values 1)
    | .member => s.member (values 0) (values 1)

inductive CoreClause where
  | e1 | e2 | e3 | e4a | e4b
  | m1 | m2 | m3 | m4 | m5 | m6 | m7 | m8
  | m9a | m9b | m10a | m10b | m11 | m12a | m12b | m13a | m13b
  deriving DecidableEq, Repr

inductive CantorianClause where
  | u1a | u1b | u2 | k1a | k1b | k2a | k2b
  | k3a | k3c | k3s | k3t | k3p | k3q | k3o | k3n | c1 | c2 | c3
  deriving DecidableEq, Repr

abbrev Clause := CoreClause ⊕ CantorianClause

def coreClauses : List CoreClause :=
  [.e1,.e2,.e3,.e4a,.e4b,.m1,.m2,.m3,.m4,.m5,.m6,.m7,.m8,
    .m9a,.m9b,.m10a,.m10b,.m11,.m12a,.m12b,.m13a,.m13b]

def cantorianClauses : List CantorianClause :=
  [.u1a,.u1b,.u2,.k1a,.k1b,.k2a,.k2b,.k3a,.k3c,.k3s,.k3t,
    .k3p,.k3q,.k3o,.k3n,.c1,.c2,.c3]

def clauses : List Clause := coreClauses.map Sum.inl ++ cantorianClauses.map Sum.inr

theorem clauses_length : clauses.length = 40 := rfl
theorem coreClauses_complete (c : CoreClause) : c ∈ coreClauses := by cases c <;> decide
theorem cantorianClauses_complete (c : CantorianClause) : c ∈ cantorianClauses := by cases c <;> decide
theorem clauses_complete (c : Clause) : c ∈ clauses := by
  cases c with
  | inl c => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨c,coreClauses_complete c,rfl⟩))
  | inr c => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨c,cantorianClauses_complete c,rfl⟩))

namespace Syntax
abbrev Term := Semiterm language Empty 4
abbrev Body := Semisentence language 4
def z : Term := .func FunctionSymbol.zero ![]
def f (index : Fin 32) (a b : Term) : Term := .func (FunctionSymbol.binary index) ![a,b]
def x : Term := .bvar 0
def y : Term := .bvar 1
def p : Term := .bvar 2
def q : Term := .bvar 3
def single (a : Term) : Term := f OperationTag.singleton a z
def unordered (a b : Term) : Term := f OperationTag.unordered a b
def pair (a b : Term) : Term := unordered (single a) (unordered a b)
def image (a : Term) : Term := f OperationTag.singletonImage a z
def frame (a : Term) : Term := pair a (image a)
def eqAtom (a b : Term) : Body := .rel RelationSymbol.equal ![a,b]
def memAtom (a b : Term) : Body := .rel RelationSymbol.member ![a,b]
def flag (index : Fin 3) (a b : Term) : Body := memAtom a (f (OperationTag.flag index) a (frame b))
def flags (a b : Term) : Body := flag 0 a b ⋏ (flag 1 a b ⋏ flag 2 a b)
def witness (index : Fin 32) (a b : Term) : Term := f index a (frame b)
def first (a : Term) : Term := f OperationTag.first a z

def coreBody : CoreClause → Body
  | .e1 => eqAtom x x
  | .e2 => (eqAtom x y ⋏ eqAtom x p) 🡒 eqAtom y p
  | .e3 => (eqAtom x y ⋏ (eqAtom p q ⋏ memAtom x p)) 🡒 memAtom y q
  | .e4a => eqAtom x y 🡒 eqAtom (single x) (single y)
  | .e4b => (eqAtom x y ⋏ eqAtom p q) 🡒 eqAtom (unordered x p) (unordered y q)
  | .m1 => (memAtom (f OperationTag.differenceWitness x y) x 🡘 memAtom (f OperationTag.differenceWitness x y) y) 🡒
      eqAtom x y
  | .m2 => memAtom y (single x) 🡘 eqAtom y x
  | .m3 => memAtom p (unordered x y) 🡘 (eqAtom p x ⋎ eqAtom p y)
  | .m4 => memAtom p (f OperationTag.inter x y) 🡘 (memAtom p x ⋏ memAtom p y)
  | .m5 => memAtom y (f OperationTag.compl x z) 🡘 ∼memAtom y x
  | .m6 => memAtom (pair (single y) (single p)) (f OperationTag.liftPair x z) 🡘 memAtom (pair y p) x
  | .m7 => memAtom (pair (single (single y)) (pair p q)) (f OperationTag.liftSecond x z) 🡘 memAtom (pair y q) x
  | .m8 => memAtom (pair (single (single y)) (pair p q)) (f OperationTag.liftFirst x z) 🡘 memAtom (pair y p) x
  | .m9a => memAtom y (f OperationTag.rightCylinder x z) 🡒
      (eqAtom y (pair (first y) (f OperationTag.second y z)) ⋏ memAtom (f OperationTag.second y z) x)
  | .m9b => (eqAtom y (pair p q) ⋏ memAtom q x) 🡒 memAtom y (f OperationTag.rightCylinder x z)
  | .m10a => memAtom y (f OperationTag.allSlice x z) 🡒 memAtom (pair p (single y)) x
  | .m10b => memAtom (pair (f OperationTag.sliceWitness y x) (single y)) x 🡒 memAtom y (f OperationTag.allSlice x z)
  | .m11 => memAtom (pair y p) (f OperationTag.converse x z) 🡘 memAtom (pair p y) x
  | .m12a => memAtom x (f OperationTag.singletonClass z z) 🡒 eqAtom x (single (f OperationTag.extract x z))
  | .m12b => eqAtom x (single y) 🡒 memAtom x (f OperationTag.singletonClass z z)
  | .m13a => (memAtom (pair x y) (f OperationTag.subsetRelation z z) ⋏ memAtom p x) 🡒 memAtom p y
  | .m13b => (memAtom (f OperationTag.subsetWitness x y) x 🡒 memAtom (f OperationTag.subsetWitness x y) y) 🡒
      memAtom (pair x y) (f OperationTag.subsetRelation z z)

def cantorianBody : CantorianClause → Body
  | .u1a => memAtom y (image x) 🡒 eqAtom y (single (f OperationTag.extract y z))
  | .u1b => memAtom y (image x) 🡒 memAtom (f OperationTag.extract y z) x
  | .u2 => memAtom y x 🡒 memAtom (single y) (image x)
  | .k1a => ∼flag 0 x y 🡒 memAtom (witness OperationTag.argument0 x y) y
  | .k1b => (∼flag 0 x y ⋏ memAtom p y) 🡒 ∼memAtom (pair (witness OperationTag.argument0 x y) (single p)) x
  | .k2a => ∼flag 1 x y 🡒 memAtom (witness OperationTag.singleton0 x y) (image y)
  | .k2b => (∼flag 1 x y ⋏ memAtom p y) 🡒 ∼memAtom (pair p (witness OperationTag.singleton0 x y)) x
  | .k3a => ∼flag 2 x y 🡒 memAtom (witness OperationTag.argument1 x y) y
  | .k3c => ∼flag 2 x y 🡒 memAtom (witness OperationTag.argument2 x y) y
  | .k3s => ∼flag 2 x y 🡒 memAtom (witness OperationTag.singleton1 x y) (image y)
  | .k3t => ∼flag 2 x y 🡒 memAtom (witness OperationTag.singleton2 x y) (image y)
  | .k3p => ∼flag 2 x y 🡒 memAtom (pair (witness OperationTag.argument1 x y) (witness OperationTag.singleton1 x y)) x
  | .k3q => ∼flag 2 x y 🡒 memAtom (pair (witness OperationTag.argument2 x y) (witness OperationTag.singleton2 x y)) x
  | .k3o => (∼flag 2 x y ⋏ ∼eqAtom (witness OperationTag.argument1 x y) (witness OperationTag.argument2 x y)) 🡒
      eqAtom (witness OperationTag.singleton1 x y) (witness OperationTag.singleton2 x y)
  | .k3n => (∼flag 2 x y ⋏ eqAtom (witness OperationTag.argument1 x y) (witness OperationTag.argument2 x y)) 🡒
      ∼eqAtom (witness OperationTag.singleton1 x y) (witness OperationTag.singleton2 x y)
  | .c1 => (flags x y ⋏ memAtom p y) 🡒 memAtom (pair p (single p)) (f OperationTag.graph y (image y))
  | .c2 => (flags x y ⋏ memAtom p (f OperationTag.graph y (image y))) 🡒 memAtom (first p) y
  | .c3 => (flags x y ⋏ memAtom p (f OperationTag.graph y (image y))) 🡒 eqAtom p (pair (first p) (single (first p)))

def body : Clause → Body
  | .inl c => coreBody c
  | .inr c => cantorianBody c

theorem body_open (c : Clause) : (body c).Open := by
  cases c with
  | inl c => cases c <;> rfl
  | inr c => cases c <;> rfl

def sentence (c : Clause) : Sentence language := ∀¹* body c
def sentences : List (Sentence language) := clauses.map sentence
theorem sentences_length : sentences.length = 40 := rfl

/-- The finite-bank guard for c3 also includes this membership atom. It is
guard metadata, not an extra logical premise in the forty-clause theory. -/
def extraGuards : Clause → List Body
  | .inr .c3 => [memAtom (first p) y]
  | _ => []

theorem extraGuards_open (c : Clause) : ∀ g ∈ extraGuards c, g.Open := by
  cases c with
  | inl _ => simp [extraGuards]
  | inr c => cases c <;> simp [extraGuards,memAtom]

end Syntax
end OpenTuring.Theory.NF.FiniteAxioms
