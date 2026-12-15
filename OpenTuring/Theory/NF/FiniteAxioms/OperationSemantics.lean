module
public import OpenTuring.Theory.NF.FiniteAxioms.NativeRelations
public import OpenTuring.Theory.NF.FiniteAxioms.OperationSyntax

/-! Literal evaluation of the native operation syntax. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.OperationSyntax
open FFL FFL.FirstOrder
variable {A : Type u} {ξ : Type v} {n : Nat} (s : Signature A)
  (env : Fin n → A) (free : ξ → A)

@[simp] theorem eval_equal (a b : Semiterm language ξ n) :
    Semiformula.Eval (s := structureOf s) env free (.rel RelationSymbol.equal ![a,b]) ↔
      s.equal (a.val (s := structureOf s) env free) (b.val (s := structureOf s) env free) := Iff.rfl

@[simp] theorem eval_member (a b : Semiterm language ξ n) :
    Semiformula.Eval (s := structureOf s) env free (.rel RelationSymbol.member ![a,b]) ↔
      s.member (a.val (s := structureOf s) env free) (b.val (s := structureOf s) env free) := Iff.rfl

@[simp] theorem val_zero :
    (zero).val (s := structureOf s) env free = s.zero := rfl

@[simp] theorem val_singletonClass :
    (singletonClass).val (s := structureOf s) env free = s.singletonClass := rfl

@[simp] theorem val_subsetRelation :
    (subsetRelation).val (s := structureOf s) env free = s.subsetRelation := rfl

@[simp] theorem val_emptySet :
    (emptySet).val (s := structureOf s) env free = s.emptySet := rfl

@[simp] theorem val_universal :
    (universal).val (s := structureOf s) env free = s.universal := rfl

@[simp] theorem val_pairs :
    (pairs).val (s := structureOf s) env free = s.pairs := rfl

@[simp] theorem val_identity :
    (identity).val (s := structureOf s) env free = s.identity := rfl

@[simp] theorem val_membershipRelation :
    (membershipRelation).val (s := structureOf s) env free = s.membershipRelation := rfl

@[simp] theorem val_triples :
    (triples).val (s := structureOf s) env free = s.triples := rfl

@[simp] theorem val_singleton (a : Semiterm language ξ n) :
    (singleton a).val (s := structureOf s) env free = s.singleton (a.val (s := structureOf s) env free) := rfl

@[simp] theorem val_compl (a : Semiterm language ξ n) :
    (compl a).val (s := structureOf s) env free = s.compl (a.val (s := structureOf s) env free) := rfl

@[simp] theorem val_liftPair (a : Semiterm language ξ n) :
    (liftPair a).val (s := structureOf s) env free = s.liftPair (a.val (s := structureOf s) env free) := rfl

@[simp] theorem val_liftSecond (a : Semiterm language ξ n) :
    (liftSecond a).val (s := structureOf s) env free = s.liftSecond (a.val (s := structureOf s) env free) := rfl

@[simp] theorem val_liftFirst (a : Semiterm language ξ n) :
    (liftFirst a).val (s := structureOf s) env free = s.liftFirst (a.val (s := structureOf s) env free) := rfl

@[simp] theorem val_rightCylinder (a : Semiterm language ξ n) :
    (rightCylinder a).val (s := structureOf s) env free = s.rightCylinder (a.val (s := structureOf s) env free) := rfl

@[simp] theorem val_allSlice (a : Semiterm language ξ n) :
    (allSlice a).val (s := structureOf s) env free = s.allSlice (a.val (s := structureOf s) env free) := rfl

@[simp] theorem val_converse (a : Semiterm language ξ n) :
    (converse a).val (s := structureOf s) env free = s.converse (a.val (s := structureOf s) env free) := rfl

@[simp] theorem val_reverse (a : Semiterm language ξ n) :
    (reverse a).val (s := structureOf s) env free = s.reverse (a.val (s := structureOf s) env free) := rfl

@[simp] theorem val_relationLift (a : Semiterm language ξ n) :
    (relationLift a).val (s := structureOf s) env free = s.relationLift (a.val (s := structureOf s) env free) := rfl

@[simp] theorem val_range (a : Semiterm language ξ n) :
    (range a).val (s := structureOf s) env free = s.range (a.val (s := structureOf s) env free) := rfl

@[simp] theorem val_domain (a : Semiterm language ξ n) :
    (domain a).val (s := structureOf s) env free = s.domain (a.val (s := structureOf s) env free) := rfl

@[simp] theorem val_singletons (a : Semiterm language ξ n) :
    (singletons a).val (s := structureOf s) env free = s.singletons (a.val (s := structureOf s) env free) := rfl

@[simp] theorem val_desingletons (a : Semiterm language ξ n) :
    (desingletons a).val (s := structureOf s) env free = s.desingletons (a.val (s := structureOf s) env free) := rfl

@[simp] theorem val_secondLift (a : Semiterm language ξ n) :
    (secondLift a).val (s := structureOf s) env free = s.secondLift (a.val (s := structureOf s) env free) := rfl

@[simp] theorem val_firstLift (a : Semiterm language ξ n) :
    (firstLift a).val (s := structureOf s) env free = s.firstLift (a.val (s := structureOf s) env free) := rfl

@[simp] theorem val_unordered (a b : Semiterm language ξ n) :
    (unordered a b).val (s := structureOf s) env free = s.unordered (a.val (s := structureOf s) env free) (b.val (s := structureOf s) env free) := rfl

@[simp] theorem val_pair (a b : Semiterm language ξ n) :
    (pair a b).val (s := structureOf s) env free = s.pair (a.val (s := structureOf s) env free) (b.val (s := structureOf s) env free) := rfl

@[simp] theorem val_inter (a b : Semiterm language ξ n) :
    (inter a b).val (s := structureOf s) env free = s.inter (a.val (s := structureOf s) env free) (b.val (s := structureOf s) env free) := rfl

@[simp] theorem val_difference (a b : Semiterm language ξ n) :
    (difference a b).val (s := structureOf s) env free = s.difference (a.val (s := structureOf s) env free) (b.val (s := structureOf s) env free) := rfl

@[simp] theorem val_union (a b : Semiterm language ξ n) :
    (union a b).val (s := structureOf s) env free = s.union (a.val (s := structureOf s) env free) (b.val (s := structureOf s) env free) := rfl

@[simp] theorem val_product (a b : Semiterm language ξ n) :
    (product a b).val (s := structureOf s) env free = s.product (a.val (s := structureOf s) env free) (b.val (s := structureOf s) env free) := rfl

@[simp] theorem val_compose (a b : Semiterm language ξ n) :
    (compose a b).val (s := structureOf s) env free = s.compose (a.val (s := structureOf s) env free) (b.val (s := structureOf s) env free) := rfl

end OpenTuring.Theory.NF.FiniteAxioms.OperationSyntax
