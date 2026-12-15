module
public import OpenTuring.Theory.NF.FiniteAxioms.OperationSyntax
public import OpenTuring.Theory.NF.FiniteAxioms.CoreDerivations

/-! A finite stock of closed relation identities for the proof compiler.
The list is fixed independently of the input comprehension formula. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
open FFL FFL.FirstOrder
open CoreDerivations OperationSyntax

inductive RelationRule where
  | singletonEquality
  | pairEquality
  | pairs
  | reverse
  | reversePair
  | rightCylinderPair
  | product
  | productPair
  | relationLift
  | relationLiftPair
  | range
  | domain
  | singletons
  | singletonImagePair
  | desingletons
  | identity
  | identityPair
  | membershipRelation
  | membershipRelationPair
  | triples
  | secondLift
  | firstLift
  | compose
  | composePair
  deriving DecidableEq, Repr

namespace RelationRule

abbrev arity : RelationRule → Nat
  | .singletonEquality => 2
  | .pairEquality => 4
  | .pairs => 1
  | .reverse => 2
  | .reversePair => 3
  | .rightCylinderPair => 3
  | .product => 3
  | .productPair => 4
  | .relationLift => 2
  | .relationLiftPair => 3
  | .range => 2
  | .domain => 2
  | .singletons => 2
  | .singletonImagePair => 2
  | .desingletons => 2
  | .identity => 1
  | .identityPair => 2
  | .membershipRelation => 1
  | .membershipRelationPair => 2
  | .triples => 1
  | .secondLift => 2
  | .firstLift => 2
  | .compose => 3
  | .composePair => 4

def body : (rule : RelationRule) → Semisentence language rule.arity
  | .singletonEquality => equal (OperationSyntax.singleton #0) (OperationSyntax.singleton #1) 🡘 equal #0 #1
  | .pairEquality => equal (OperationSyntax.pair #0 #1) (OperationSyntax.pair #2 #3) 🡘 (equal #0 #2 ⋏ equal #1 #3)
  | .pairs => member #0 OperationSyntax.pairs 🡘 ∃¹ ∃¹ equal #2 (OperationSyntax.pair #1 #0)
  | .reverse => member #1 (OperationSyntax.reverse #0) 🡘 ∃¹ ∃¹ (equal #3 (OperationSyntax.pair #1 #0) ⋏ member (OperationSyntax.pair #0 #1) #2)
  | .reversePair => member (OperationSyntax.pair #1 #2) (OperationSyntax.reverse #0) 🡘 member (OperationSyntax.pair #2 #1) #0
  | .rightCylinderPair => member (OperationSyntax.pair #1 #2) (OperationSyntax.rightCylinder #0) 🡘 member #2 #0
  | .product => member #2 (OperationSyntax.product #0 #1) 🡘 ∃¹ ∃¹ (equal #4 (OperationSyntax.pair #1 #0) ⋏ (member #1 #2 ⋏ member #0 #3))
  | .productPair => member (OperationSyntax.pair #2 #3) (OperationSyntax.product #0 #1) 🡘 (member #2 #0 ⋏ member #3 #1)
  | .relationLift => member #1 (OperationSyntax.relationLift #0) 🡘 ∃¹ ∃¹ (equal #3 (OperationSyntax.pair (OperationSyntax.singleton #1) (OperationSyntax.singleton #0)) ⋏ member (OperationSyntax.pair #1 #0) #2)
  | .relationLiftPair => member (OperationSyntax.pair (OperationSyntax.singleton #1) (OperationSyntax.singleton #2)) (OperationSyntax.relationLift #0) 🡘 member (OperationSyntax.pair #1 #2) #0
  | .range => member #1 (OperationSyntax.range #0) 🡘 ∃¹ member (OperationSyntax.pair #0 #2) #1
  | .domain => member #1 (OperationSyntax.domain #0) 🡘 ∃¹ member (OperationSyntax.pair #2 #0) #1
  | .singletons => member #1 (OperationSyntax.singletons #0) 🡘 ∃¹ (equal #2 (OperationSyntax.singleton #0) ⋏ member #0 #1)
  | .singletonImagePair => member (OperationSyntax.singleton #1) (OperationSyntax.singletons #0) 🡘 member #1 #0
  | .desingletons => member #1 (OperationSyntax.desingletons #0) 🡘 member (OperationSyntax.singleton #1) #0
  | .identity => member #0 OperationSyntax.identity 🡘 ∃¹ equal #1 (OperationSyntax.pair #0 #0)
  | .identityPair => member (OperationSyntax.pair #0 #1) OperationSyntax.identity 🡘 equal #0 #1
  | .membershipRelation => member #0 OperationSyntax.membershipRelation 🡘 ∃¹ ∃¹ (equal #2 (OperationSyntax.pair (OperationSyntax.singleton #1) #0) ⋏ member #1 #0)
  | .membershipRelationPair => member (OperationSyntax.pair (OperationSyntax.singleton #0) #1) OperationSyntax.membershipRelation 🡘 member #0 #1
  | .triples => member #0 OperationSyntax.triples 🡘 ∃¹ ∃¹ ∃¹ equal #3 (OperationSyntax.pair (OperationSyntax.singleton (OperationSyntax.singleton #2)) (OperationSyntax.pair #1 #0))
  | .secondLift => member #1 (OperationSyntax.secondLift #0) 🡘 ∃¹ ∃¹ ∃¹ (equal #4 (OperationSyntax.pair (OperationSyntax.singleton (OperationSyntax.singleton #2)) (OperationSyntax.pair #1 #0)) ⋏ member (OperationSyntax.pair #2 #0) #3)
  | .firstLift => member #1 (OperationSyntax.firstLift #0) 🡘 ∃¹ ∃¹ ∃¹ (equal #4 (OperationSyntax.pair (OperationSyntax.singleton (OperationSyntax.singleton #2)) (OperationSyntax.pair #1 #0)) ⋏ member (OperationSyntax.pair #2 #1) #3)
  | .compose => member #2 (OperationSyntax.compose #0 #1) 🡘 ∃¹ ∃¹ ∃¹ (equal #5 (OperationSyntax.pair #2 #0) ⋏ (member (OperationSyntax.pair #2 #1) #3 ⋏ member (OperationSyntax.pair #1 #0) #4))
  | .composePair => member (OperationSyntax.pair #2 #3) (OperationSyntax.compose #0 #1) 🡘 ∃¹ (member (OperationSyntax.pair #3 #0) #1 ⋏ member (OperationSyntax.pair #0 #4) #2)

def sentence (rule : RelationRule) : Sentence language := ∀¹* rule.body

end RelationRule
end OpenTuring.Theory.NF.FiniteAxioms
