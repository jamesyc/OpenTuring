module
public import OpenTuring.Theory.NF.FiniteBasis.Terms

/-! Finite relational expressions as scoped first-order terms. The evaluation
lemmas identify them exactly with the already verified finite NF operations. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteBasis.Reified

def pair {n : Nat} (a b : Term n) : Term n := unordered (singleton a) (unordered a b)
def empty {n : Nat} : Term n := inter singletonClass (compl singletonClass)
def universal {n : Nat} : Term n := compl empty
def difference {n : Nat} (x y : Term n) : Term n := inter x (compl y)
def pairs {n : Nat} : Term n := rightCylinder universal
def reverse {n : Nat} (r : Term n) : Term n := inter (converse r) pairs
def product {n : Nat} (x y : Term n) : Term n := inter (reverse (rightCylinder x)) (rightCylinder y)
def relationLift {n : Nat} (r : Term n) : Term n := inter (liftPair r) (product singletonClass singletonClass)
def range {n : Nat} (r : Term n) : Term n := compl (allSlice (compl (relationLift r)))
def domain {n : Nat} (r : Term n) : Term n := range (reverse r)
def singletons {n : Nat} (x : Term n) : Term n := range (relationLift (rightCylinder x))
def desingletons {n : Nat} (x : Term n) : Term n := allSlice (rightCylinder x)
def identity {n : Nat} : Term n := inter (inter subsetRelation pairs) (reverse subsetRelation)
def membershipRelation {n : Nat} : Term n := inter subsetRelation (product singletonClass universal)
def triples {n : Nat} : Term n := product (singletons singletonClass) pairs
def secondLift {n : Nat} (r : Term n) : Term n := inter (liftSecond r) triples
def firstLift {n : Nat} (r : Term n) : Term n := inter (liftFirst r) triples
def compose {n : Nat} (r s : Term n) : Term n := range (inter (firstLift (reverse r)) (secondLift s))
def union {n : Nat} (a b : Term n) : Term n := compl (inter (compl a) (compl b))

variable {V : Type u} {E : V → V → Prop} (basis : FiniteBasis E) {n : Nat}
  (env : Fin n → V)

@[simp] theorem eval_pair (a b : Term n) :
    eval basis env (pair a b) = basis.pair (eval basis env a) (eval basis env b) := rfl
@[simp] theorem eval_empty :
    eval basis env empty = basis.empty := rfl
@[simp] theorem eval_universal :
    eval basis env universal = basis.universal := rfl
@[simp] theorem eval_difference (x y : Term n) :
    eval basis env (difference x y) = basis.difference (eval basis env x) (eval basis env y) := rfl
@[simp] theorem eval_pairs :
    eval basis env pairs = basis.pairs := rfl
@[simp] theorem eval_reverse (r : Term n) :
    eval basis env (reverse r) = basis.reverse (eval basis env r) := rfl
@[simp] theorem eval_product (x y : Term n) :
    eval basis env (product x y) = basis.product (eval basis env x) (eval basis env y) := rfl
@[simp] theorem eval_relationLift (r : Term n) :
    eval basis env (relationLift r) = basis.relationLift (eval basis env r) := rfl
@[simp] theorem eval_range (r : Term n) :
    eval basis env (range r) = basis.range (eval basis env r) := rfl
@[simp] theorem eval_domain (r : Term n) :
    eval basis env (domain r) = basis.domain (eval basis env r) := rfl
@[simp] theorem eval_singletons (x : Term n) :
    eval basis env (singletons x) = basis.singletons (eval basis env x) := rfl
@[simp] theorem eval_desingletons (x : Term n) :
    eval basis env (desingletons x) = basis.desingletons (eval basis env x) := rfl
@[simp] theorem eval_identity :
    eval basis env identity = basis.identity := rfl
@[simp] theorem eval_membershipRelation :
    eval basis env membershipRelation = basis.membershipRelation := rfl
@[simp] theorem eval_triples :
    eval basis env triples = basis.triples := rfl
@[simp] theorem eval_secondLift (r : Term n) :
    eval basis env (secondLift r) = basis.secondLift (eval basis env r) := rfl
@[simp] theorem eval_firstLift (r : Term n) :
    eval basis env (firstLift r) = basis.firstLift (eval basis env r) := rfl
@[simp] theorem eval_compose (r s : Term n) :
    eval basis env (compose r s) = basis.compose (eval basis env r) (eval basis env s) := rfl
@[simp] theorem eval_union (a b : Term n) :
    eval basis env (union a b) = basis.union (eval basis env a) (eval basis env b) := rfl

end OpenTuring.Theory.NF.FiniteBasis.Reified
