module
public import OpenTuring.Theory.NF.FiniteAxioms.InternalTerms
public import OpenTuring.Theory.NF.FiniteAxioms.RelationInternalization
public import OpenTuring.FirstOrder.InternalTermIteration.Proofs

/-! Unbounded singleton and relation-lift proof transformations.
These are assertions about the actual internal core-NF proof checker in
every IΣ₁ model, including for nonstandard iteration counts. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.InternalTerms
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem raise_equal (count : V) (x y : Bootstrapping.Term V language) :
    coreTheory.internalize V ⊢ equal (raise count x) (raise count y) 🡘 equal x y := by
  let templates : Fin 2 → ClosedSemiterm language 1 := fun _ => OperationSyntax.singleton #0
  let relation : Semisentence language 2 := CoreDerivations.equal #0 #1
  have fixed : coreTheory.Proof (∀¹* InternalTermIteration.preservationBody templates relation) := by
    simpa [InternalTermIteration.preservationBody,templates,relation,RelationRule.sentence,
      RelationRule.body,CoreDerivations.equal,OperationSyntax.singleton,OperationSyntax.binary,
      OperationSyntax.zero,Rew.func]
      using RelationRule.derivation .singletonEquality
  have result := InternalTermIteration.preservation_iterate templates relation fixed
    (by decide) ![x,y] count
  simpa [templates,relation,raise,equal,CoreDerivations.equal,
    Sentence.typed_quote_def,Matrix.comp_vecCons',Matrix.constant_eq_singleton] using result

theorem relation_iterate_pair (count : V) (r x y : Bootstrapping.Term V language) :
    coreTheory.internalize V ⊢
      member (pair (raise count x) (raise count y)) (relationIterate count r) 🡘
      member (pair x y) r := by
  let templates : Fin 3 → ClosedSemiterm language 1 :=
    ![OperationSyntax.relationLift #0,OperationSyntax.singleton #0,OperationSyntax.singleton #0]
  let relation : Semisentence language 3 := CoreDerivations.member (OperationSyntax.pair #1 #2) #0
  have fixed : coreTheory.Proof (∀¹* InternalTermIteration.preservationBody templates relation) := by
    simpa [InternalTermIteration.preservationBody,templates,relation,RelationRule.sentence,
      RelationRule.body,CoreDerivations.member,OperationSyntax.relationLift,OperationSyntax.product,
      OperationSyntax.reverse,OperationSyntax.rightCylinder,OperationSyntax.pairs,OperationSyntax.universal,
      OperationSyntax.emptySet,OperationSyntax.singletonClass,OperationSyntax.liftPair,
      OperationSyntax.inter,OperationSyntax.compl,OperationSyntax.converse,OperationSyntax.singleton,
      OperationSyntax.pair,OperationSyntax.unordered,OperationSyntax.binary,OperationSyntax.zero,Rew.func]
      using RelationRule.derivation .relationLiftPair
  have result := InternalTermIteration.preservation_iterate templates relation fixed
    (by decide) ![r,x,y] count
  simpa [templates,relation,raise,relationIterate,member,pair,term,CoreDerivations.member,
    Sentence.typed_quote_def,OperationSyntax.pair,OperationSyntax.singleton,OperationSyntax.unordered,
    OperationSyntax.binary,OperationSyntax.zero,Matrix.comp_vecCons',Matrix.constant_eq_singleton]
    using result

end OpenTuring.Theory.NF.FiniteAxioms.InternalTerms
