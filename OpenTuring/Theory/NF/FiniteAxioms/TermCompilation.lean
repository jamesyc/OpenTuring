module
public import OpenTuring.Theory.NF.FiniteAxioms.Syntax
public import OpenTuring.Theory.NF.FiniteBasis.TermCompiler
public import OpenTuring.FirstOrder.TermInterpretation

/-! Lower the pure-NF operation terms to the literal finite presentation.
Unary operations use their specified binary symbol with the constant in the
unused position. The operation interpretation fixes only the first twelve
functions; all later witness functions remain independent inputs.

The evaluation theorem concerns these concrete operations. It does not
assert that arbitrary choices for the later witnesses satisfy the clauses. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
open FFL FFL.FirstOrder

namespace TermCompilation
abbrev TargetTerm (arity : Nat) := ClosedSemiterm language arity

def z {n : Nat} : TargetTerm n := .func FunctionSymbol.zero ![]
def binary {n : Nat} (index : Fin 32) (a b : TargetTerm n) : TargetTerm n :=
  .func (FunctionSymbol.binary index) ![a,b]

def template {arity : Nat} (symbol : FiniteBasis.Reified.FunctionSymbol arity) : TargetTerm arity :=
  match symbol with
  | .singleton => binary 0 (.bvar 0) z
  | .unordered => binary 1 (.bvar 0) (.bvar 1)
  | .inter => binary 2 (.bvar 0) (.bvar 1)
  | .compl => binary 3 (.bvar 0) z
  | .liftPair => binary 4 (.bvar 0) z
  | .liftSecond => binary 5 (.bvar 0) z
  | .liftFirst => binary 6 (.bvar 0) z
  | .rightCylinder => binary 7 (.bvar 0) z
  | .allSlice => binary 8 (.bvar 0) z
  | .converse => binary 9 (.bvar 0) z
  | .singletonClass => binary 10 z z
  | .subsetRelation => binary 11 z z

def interpretation : OpenTuring.FirstOrder.TermInterpretation FiniteBasis.Reified.language language :=
  ⟨template⟩

def lower {arity : Nat} (term : FiniteBasis.Reified.Term arity) : TargetTerm arity :=
  interpretation.translate term

/-- Read the operation symbols directly in a native finite signature,
without identifying native equality with Lean equality. -/
@[instance_reducible] def rawStructure {A : Type u} (s : Signature A) :
    Tarski.Structure FiniteBasis.Reified.language A where
  func {k} symbol values := match (show FiniteBasis.Reified.FunctionSymbol k from symbol) with
    | .singleton => s.singleton (values 0)
    | .unordered => s.unordered (values 0) (values 1)
    | .inter => s.inter (values 0) (values 1)
    | .compl => s.compl (values 0)
    | .liftPair => s.liftPair (values 0)
    | .liftSecond => s.liftSecond (values 0)
    | .liftFirst => s.liftFirst (values 0)
    | .rightCylinder => s.rightCylinder (values 0)
    | .allSlice => s.allSlice (values 0)
    | .converse => s.converse (values 0)
    | .singletonClass => s.singletonClass
    | .subsetRelation => s.subsetRelation
  rel {_} impossible _ := Empty.elim impossible

def rawEval {A : Type u} (s : Signature A) {arity : Nat} (env : Fin arity → A)
    (term : FiniteBasis.Reified.Term arity) : A :=
  term.val (s := rawStructure s) env Empty.elim

theorem raw_compatible {A : Type u} (s : Signature A) :
    interpretation.Compatible (rawStructure s) (structureOf s) := by
  intro arity symbol values
  cases symbol <;> rfl

theorem lower_raw_eval {A : Type u} (s : Signature A) {arity : Nat} (env : Fin arity → A)
    (term : FiniteBasis.Reified.Term arity) :
    (lower term).val (s := structureOf s) env Empty.elim = rawEval s env term :=
  interpretation.eval_translate _ _ (raw_compatible s) env Empty.elim term

def operationSignature {V : Type u} {E : V → V → Prop} (basis : FiniteBasis E)
    (zero : V) (other : Fin 32 → V → V → V) : Signature V where
  zero := zero
  function index x y := match index.val with
    | 0 => basis.singleton x
    | 1 => basis.unordered x y
    | 2 => basis.inter x y
    | 3 => basis.compl x
    | 4 => basis.liftPair x
    | 5 => basis.liftSecond x
    | 6 => basis.liftFirst x
    | 7 => basis.rightCylinder x
    | 8 => basis.allSlice x
    | 9 => basis.converse x
    | 10 => basis.singletonClass
    | 11 => basis.subsetRelation
    | _ => other index x y
  equal := Eq
  member := E

theorem compatible {V : Type u} {E : V → V → Prop} (basis : FiniteBasis E)
    (zero : V) (other : Fin 32 → V → V → V) :
    interpretation.Compatible (FiniteBasis.Reified.structureOf basis)
      (structureOf (operationSignature basis zero other)) := by
  intro arity symbol values
  cases symbol <;> rfl

theorem lower_eval {V : Type u} {E : V → V → Prop} (basis : FiniteBasis E)
    (zero : V) (other : Fin 32 → V → V → V) {arity : Nat} (env : Fin arity → V)
    (term : FiniteBasis.Reified.Term arity) :
    (lower term).val (s := structureOf (operationSignature basis zero other)) env Empty.elim =
      FiniteBasis.Reified.eval basis env term :=
  interpretation.eval_translate _ _ (compatible basis zero other) env Empty.elim term

def witness (type : Int) (types : List Int) (p : TypeAnnotatedFormula) : TargetTerm types.length :=
  lower (FiniteBasis.Reified.witness type types p)

theorem witness_spec {V : Type u} {E : V → V → Prop} (basis : FiniteBasis E)
    (zero : V) (other : Fin 32 → V → V → V) (type : Int) (types : List Int)
    (p : TypeAnnotatedFormula) (checked : p.check (type::types) = true)
    (env : Fin types.length → V) (x : V) :
    E x ((witness type types p).val (s := structureOf (operationSignature basis zero other))
      env Empty.elim) ↔
      p.formula.evalScoped E (by simpa using (p.sound (type::types) checked).1) (Fin.cases x env) := by
  rw [witness,lower_eval]
  exact FiniteBasis.Reified.witness_scoped_spec basis type types p checked env x

end TermCompilation
end OpenTuring.Theory.NF.FiniteAxioms
