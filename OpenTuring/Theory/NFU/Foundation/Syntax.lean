module
public import OpenTuring.Theory.NFU.Syntax
public import Foundation.FirstOrder.Tarski.Operator

/-! A Foundation proof backend for the existing NFU formula language.
There are no function symbols. Equality, membership, and the unary set
predicate are distinct relation symbols; equality uses Foundation's usual
logical equality interface. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation
open FFL FFL.FirstOrder
open OpenTuring.Logic.Membership (pushValue)

inductive RelationSymbol : Nat → Type where
  | equal : RelationSymbol 2
  | member : RelationSymbol 2
  | set : RelationSymbol 1
  deriving DecidableEq

abbrev language : Language := ⟨fun _ => Empty,RelationSymbol⟩

instance : language.Eq := ⟨RelationSymbol.equal⟩

@[instance_reducible] def structureOf {V : Type u} (S : V → Prop) (E : V → V → Prop) :
    Tarski.Structure language V where
  func {_} symbol _ := Empty.elim symbol
  rel {k} symbol values := match (show RelationSymbol k from symbol) with
    | .equal => values 0 = values 1
    | .member => E (values 0) (values 1)
    | .set => S (values 0)

instance structureOf_eq {V : Type u} (S : V → Prop) (E : V → V → Prop) :
    letI := structureOf S E
    Tarski.Structure.Eq language V := by
  let := structureOf S E
  exact ⟨fun _ _ => Iff.rfl⟩

def ofFormula : (p : NFU.Formula) → {n : Nat} → p.Bound n → Semisentence language n
  | .bot,_,_ => ⊥
  | .set i,_,scope => .rel RelationSymbol.set ![.bvar ⟨i,scope⟩]
  | .mem i j,_,scope => .rel RelationSymbol.member ![.bvar ⟨i,scope.1⟩,.bvar ⟨j,scope.2⟩]
  | .eq i j,_,scope => .rel RelationSymbol.equal ![.bvar ⟨i,scope.1⟩,.bvar ⟨j,scope.2⟩]
  | .and p q,_,scope => ofFormula p scope.1 ⋏ ofFormula q scope.2
  | .or p q,_,scope => ofFormula p scope.1 ⋎ ofFormula q scope.2
  | .imp p q,_,scope => ofFormula p scope.1 🡒 ofFormula q scope.2
  | .all p,_,scope => .all (ofFormula p scope)
  | .ex p,_,scope => .exs (ofFormula p scope)

def setPredicate {V : Type u} (ambient : Tarski.Structure language V) (x : V) : Prop :=
  ambient.rel RelationSymbol.set ![x]

def membership {V : Type u} (ambient : Tarski.Structure language V) (x y : V) : Prop :=
  ambient.rel RelationSymbol.member ![x,y]

private theorem push_env {V : Type u} {n : Nat} (env : Nat → V) (x : V) :
    (fun i : Fin (n+1) => pushValue env x i.val) = x :> (fun i : Fin n => env i.val) := by
  funext i
  cases i using Fin.cases <;> rfl

variable {V : Type u} [ambient : Tarski.Structure language V] [Tarski.Structure.Eq language V]

theorem ofFormula_eval (p : NFU.Formula) {n : Nat} (scope : p.Bound n) (env : Nat → V) :
    (ofFormula p scope).Evalb (fun i => env i.val) ↔
      p.eval (setPredicate ambient) (membership ambient) env := by
  induction p generalizing n env with
  | bot => rfl
  | set i =>
    change ambient.rel RelationSymbol.set
      (fun j => Semiterm.val (fun k => env k.val) Empty.elim
        ((![.bvar ⟨i,scope⟩] : Fin 1 → Semiterm language Empty n) j)) ↔ _
    have same : (fun j => Semiterm.val (fun k => env k.val) Empty.elim
        ((![.bvar ⟨i,scope⟩] : Fin 1 → Semiterm language Empty n) j)) = ![env i] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j
    rw [same]
    rfl
  | mem i j =>
    change ambient.rel RelationSymbol.member
      (fun k => Semiterm.val (fun k => env k.val) Empty.elim
        ((![.bvar ⟨i,scope.1⟩,.bvar ⟨j,scope.2⟩] : Fin 2 → Semiterm language Empty n) k)) ↔ _
    have same : (fun k => Semiterm.val (fun k => env k.val) Empty.elim
        ((![.bvar ⟨i,scope.1⟩,.bvar ⟨j,scope.2⟩] : Fin 2 → Semiterm language Empty n) k)) = ![env i,env j] := by
      funext k
      cases k using Fin.cases with
      | zero => rfl
      | succ k =>
        cases k using Fin.cases with
        | zero => rfl
        | succ k => exact Fin.elim0 k
    rw [same]
    rfl
  | eq i j =>
    change ambient.rel RelationSymbol.equal
      (fun k => Semiterm.val (fun k => env k.val) Empty.elim
        ((![.bvar ⟨i,scope.1⟩,.bvar ⟨j,scope.2⟩] : Fin 2 → Semiterm language Empty n) k)) ↔ _
    have same : (fun k => Semiterm.val (fun k => env k.val) Empty.elim
        ((![.bvar ⟨i,scope.1⟩,.bvar ⟨j,scope.2⟩] : Fin 2 → Semiterm language Empty n) k)) = ![env i,env j] := by
      funext k
      cases k using Fin.cases with
      | zero => rfl
      | succ k =>
        cases k using Fin.cases with
        | zero => rfl
        | succ k => exact Fin.elim0 k
    rw [same]
    exact Tarski.Structure.Eq.eq (L := language) (env i) (env j)
  | and p q hp hq => exact and_congr (hp scope.1 env) (hq scope.2 env)
  | or p q hp hq => exact or_congr (hp scope.1 env) (hq scope.2 env)
  | imp p q hp hq =>
    simpa only [ofFormula,NFU.Formula.eval,LogicalConnective.HomClass.map_imply,LogicalConnective.Prop.arrow_eq]
      using imp_congr (hp scope.1 env) (hq scope.2 env)
  | all p ih =>
    change (∀x, (ofFormula p scope).Evalb (x :> (fun i => env i.val))) ↔
      ∀x, p.eval (setPredicate ambient) (membership ambient) (pushValue env x)
    exact forall_congr' fun x => (by simpa only [push_env] using ih scope (pushValue env x))
  | ex p ih =>
    change (∃x, (ofFormula p scope).Evalb (x :> (fun i => env i.val))) ↔
      ∃x, p.eval (setPredicate ambient) (membership ambient) (pushValue env x)
    exact exists_congr fun x => (by simpa only [push_env] using ih scope (pushValue env x))

end OpenTuring.Theory.NFU.Foundation
