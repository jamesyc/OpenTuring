module
public import OpenTuring.Theory.NF.FiniteAxioms.CoreDerivations
public import OpenTuring.Theory.NF.FiniteAxioms.OperationSyntax
public import OpenTuring.FirstOrder.OpenProof.Rules

/-! Finite syntactic proofs of the quantified operation laws.
The Skolem arguments are the literal functions prescribed by the core
clauses; the proof values contain the required quantifier inferences. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.QuantifierDerivations
open FFL FFL.FirstOrder
open Rewriting LawfulSyntacticRewriting
open OpenTuring.FirstOrder CoreDerivations OperationSyntax

def coreInstance (instanceData : CoreInstance) :
    OpenProof coreTheory instanceData.toInstance.opened :=
  OpenProof.axiomInstance _ instanceData.allowed instanceData.values

def allSliceBody : Semisentence language 2 :=
  member #1 (allSlice #0) 🡘 ∀¹ member (pair #0 (singleton #2)) #1

def allSlice : coreTheory.Proof (∀¹* allSliceBody) := by
  let premise : Proposition language := member &1 (OperationSyntax.allSlice &0)
  let predicate : Semiproposition language 1 := member (pair #0 (singleton &1)) &0
  let witness : SyntacticTerm language := binary 16 &1 &0
  have pointwise : OpenProof coreTheory (premise.shift 🡒 predicate.free) :=
    (coreInstance ⟨.m10a,![&1,&2,&0,zero]⟩).cast (by
      simp [CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
        Syntax.coreBody,Syntax.memAtom,Syntax.f,Syntax.z,Syntax.pair,Syntax.unordered,
        Syntax.single,Syntax.x,Syntax.y,Syntax.p,premise,predicate,member,
        OperationSyntax.allSlice,pair,unordered,OperationSyntax.singleton,binary,zero])
  have backwardInstance : OpenProof coreTheory ((predicate/[witness]) 🡒 premise) :=
    (coreInstance ⟨.m10b,![&0,&1,zero,zero]⟩).cast (by
      simp [CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
        Syntax.coreBody,Syntax.memAtom,Syntax.f,Syntax.z,Syntax.pair,Syntax.unordered,
        Syntax.single,Syntax.x,Syntax.y,premise,predicate,witness,member,
        OperationSyntax.allSlice,pair,unordered,OperationSyntax.singleton,binary,zero,Rewriting.subst])
  have combined := OpenProof.iffIntro (OpenProof.allConsequent pointwise)
    (OpenProof.impTrans (OpenProof.specializeLaw predicate witness) backwardInstance)
  exact OpenProof.close allSliceBody (combined.cast (by
    simp [QuantifierProof.openBody,allSliceBody,premise,predicate,member,
      OperationSyntax.allSlice,pair,unordered,OperationSyntax.singleton,binary,zero,Rew.q_embSubsts]))

def singletonClassBody : Semisentence language 1 :=
  member #0 singletonClass 🡘 ∃¹ equal #1 (singleton #0)

def singletonClass : coreTheory.Proof (∀¹* singletonClassBody) := by
  let premise : Proposition language := member &0 OperationSyntax.singletonClass
  let predicate : Semiproposition language 1 := equal &0 (singleton #0)
  let witness : SyntacticTerm language := binary 15 &0 zero
  have forwardInstance : OpenProof coreTheory (premise 🡒 predicate/[witness]) :=
    (coreInstance ⟨.m12a,![&0,zero,zero,zero]⟩).cast (by
      simp [CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
        Syntax.coreBody,Syntax.memAtom,Syntax.eqAtom,Syntax.f,Syntax.z,Syntax.single,
        Syntax.x,premise,predicate,witness,member,equal,OperationSyntax.singletonClass,
        OperationSyntax.singleton,binary,zero,Rewriting.subst])
  have backwardInstance : OpenProof coreTheory (predicate.free 🡒 premise.shift) :=
    (coreInstance ⟨.m12b,![&1,&0,zero,zero]⟩).cast (by
      simp [CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
        Syntax.coreBody,Syntax.memAtom,Syntax.eqAtom,Syntax.f,Syntax.z,Syntax.single,
        Syntax.x,Syntax.y,premise,predicate,member,equal,OperationSyntax.singletonClass,
        OperationSyntax.singleton,binary,zero])
  have combined := OpenProof.iffIntro (OpenProof.exsConsequent witness forwardInstance)
    (OpenProof.exsAntecedent backwardInstance)
  exact OpenProof.close singletonClassBody (combined.cast (by
    simp [QuantifierProof.openBody,singletonClassBody,premise,predicate,member,equal,
      OperationSyntax.singletonClass,OperationSyntax.singleton,binary,zero,Rew.q_embSubsts]))

def subsetRelationBody : Semisentence language 2 :=
  member (pair #1 #0) subsetRelation 🡘 ∀¹ (member #0 #2 🡒 member #0 #1)

def subsetRelation : coreTheory.Proof (∀¹* subsetRelationBody) := by
  let premise : Proposition language := member (pair &1 &0) OperationSyntax.subsetRelation
  let predicate : Semiproposition language 1 := member #0 &1 🡒 member #0 &0
  let witness : SyntacticTerm language := binary 17 &1 &0
  have forwardInstance : OpenProof coreTheory
      ((premise.shift ⋏ member &0 &2) 🡒 member &0 &1) :=
    (coreInstance ⟨.m13a,![&2,&1,&0,zero]⟩).cast (by
      simp [CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
        Syntax.coreBody,Syntax.memAtom,Syntax.f,Syntax.z,Syntax.pair,Syntax.unordered,
        Syntax.single,Syntax.x,Syntax.y,Syntax.p,premise,member,
        OperationSyntax.subsetRelation,pair,unordered,OperationSyntax.singleton,binary,zero])
  have pointwise : OpenProof coreTheory (premise.shift 🡒 predicate.free) :=
    (OpenProof.curry forwardInstance).cast (by simp [predicate,member,Rewriting.free])
  have backwardInstance : OpenProof coreTheory (predicate/[witness] 🡒 premise) :=
    (coreInstance ⟨.m13b,![&1,&0,zero,zero]⟩).cast (by
      simp [CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
        Syntax.coreBody,Syntax.memAtom,Syntax.f,Syntax.z,Syntax.pair,Syntax.unordered,
        Syntax.single,Syntax.x,Syntax.y,premise,predicate,witness,member,
        OperationSyntax.subsetRelation,pair,unordered,OperationSyntax.singleton,binary,zero,Rewriting.subst])
  have combined := OpenProof.iffIntro (OpenProof.allConsequent pointwise)
    (OpenProof.impTrans (OpenProof.specializeLaw predicate witness) backwardInstance)
  exact OpenProof.close subsetRelationBody (combined.cast (by
    simp [QuantifierProof.openBody,subsetRelationBody,premise,predicate,member,
      OperationSyntax.subsetRelation,pair,unordered,OperationSyntax.singleton,binary,zero,Rew.q_embSubsts]))

def rightCylinderBody : Semisentence language 2 :=
  member #1 (rightCylinder #0) 🡘
    ∃¹ ∃¹ (equal #3 (pair #1 #0) ⋏ member #0 #2)

def rightCylinder : coreTheory.Proof (∀¹* rightCylinderBody) := by
  let premise : Proposition language := member &1 (OperationSyntax.rightCylinder &0)
  let predicate : Semiproposition language 1 :=
    ∃¹ (equal &1 (pair #1 #0) ⋏ member #0 &0)
  let first : SyntacticTerm language := binary 13 &1 zero
  let second : SyntacticTerm language := binary 14 &1 zero
  let inner : Semiproposition language 1 := equal &1 (pair (Rew.bShift first) #0) ⋏ member #0 &0
  have forwardInstance : OpenProof coreTheory (premise 🡒 inner/[second]) :=
    (coreInstance ⟨.m9a,![&0,&1,zero,zero]⟩).cast (by
      simp [CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
        Syntax.coreBody,Syntax.memAtom,Syntax.eqAtom,Syntax.f,Syntax.z,Syntax.pair,Syntax.unordered,
        Syntax.single,Syntax.first,Syntax.x,Syntax.y,premise,inner,first,second,member,equal,
        OperationSyntax.rightCylinder,pair,unordered,OperationSyntax.singleton,binary,zero,Rewriting.subst])
  have forwardInner : OpenProof coreTheory (premise 🡒 predicate/[first]) :=
    (OpenProof.exsConsequent second forwardInstance).cast (by
      simp [predicate,inner,member,equal,pair,unordered,OperationSyntax.singleton,binary,zero,
        Rewriting.subst,Rew.q_subst])
  let innerShift : Semiproposition language 1 := equal &2 (pair &0 #0) ⋏ member #0 &1
  have backwardInstance : OpenProof coreTheory (innerShift.free 🡒 premise.shift.shift) :=
    (coreInstance ⟨.m9b,![&2,&3,&1,&0]⟩).cast (by
      simp [CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
        Syntax.coreBody,Syntax.memAtom,Syntax.eqAtom,Syntax.f,Syntax.z,Syntax.pair,Syntax.unordered,
        Syntax.single,Syntax.x,Syntax.y,Syntax.p,Syntax.q,premise,innerShift,member,equal,
        OperationSyntax.rightCylinder,pair,unordered,OperationSyntax.singleton,binary,zero])
  have backwardInner : OpenProof coreTheory (predicate.free 🡒 premise.shift) :=
    (OpenProof.exsAntecedent (consequent := premise.shift) backwardInstance).cast (by
      simp [predicate,innerShift,member,equal,pair,unordered,OperationSyntax.singleton,binary,zero,
        Rew.q_free]
      rfl)
  have combined := OpenProof.iffIntro (OpenProof.exsConsequent first forwardInner)
    (OpenProof.exsAntecedent backwardInner)
  exact OpenProof.close rightCylinderBody (combined.cast (by
    simp [QuantifierProof.openBody,rightCylinderBody,premise,predicate,member,equal,
      OperationSyntax.rightCylinder,pair,unordered,OperationSyntax.singleton,binary,zero,Rew.q_embSubsts]))

/-- The partial lift operations are used only at the shapes specified by
their clauses. No unrestricted function congruence is introduced. -/
def liftPairBody : Semisentence language 3 :=
  member (pair (singleton #1) (singleton #0)) (liftPair #2) 🡘 member (pair #1 #0) #2

def liftPair : coreTheory.Proof (∀¹* liftPairBody) :=
  OpenProof.close liftPairBody ((coreInstance ⟨.m6,![&2,&1,&0,zero]⟩).cast (by
    simp [CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
      QuantifierProof.openBody,liftPairBody,member,OperationSyntax.liftPair,
      pair,unordered,OperationSyntax.singleton,binary,zero,Syntax.coreBody,Syntax.memAtom,
      Syntax.f,Syntax.z,Syntax.pair,Syntax.unordered,Syntax.single,Syntax.x,Syntax.y,Syntax.p]))

def liftSecondBody : Semisentence language 4 :=
  member (pair (singleton (singleton #2)) (pair #1 #0)) (liftSecond #3) 🡘
    member (pair #2 #0) #3

def liftSecond : coreTheory.Proof (∀¹* liftSecondBody) :=
  OpenProof.close liftSecondBody ((coreInstance ⟨.m7,![&3,&2,&1,&0]⟩).cast (by
    simp [CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
      QuantifierProof.openBody,liftSecondBody,member,OperationSyntax.liftSecond,
      pair,unordered,OperationSyntax.singleton,binary,zero,Syntax.coreBody,Syntax.memAtom,
      Syntax.f,Syntax.z,Syntax.pair,Syntax.unordered,Syntax.single,Syntax.x,Syntax.y,Syntax.p,Syntax.q]))

def liftFirstBody : Semisentence language 4 :=
  member (pair (singleton (singleton #2)) (pair #1 #0)) (liftFirst #3) 🡘
    member (pair #2 #1) #3

def liftFirst : coreTheory.Proof (∀¹* liftFirstBody) :=
  OpenProof.close liftFirstBody ((coreInstance ⟨.m8,![&3,&2,&1,&0]⟩).cast (by
    simp [CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
      QuantifierProof.openBody,liftFirstBody,member,OperationSyntax.liftFirst,
      pair,unordered,OperationSyntax.singleton,binary,zero,Syntax.coreBody,Syntax.memAtom,
      Syntax.f,Syntax.z,Syntax.pair,Syntax.unordered,Syntax.single,Syntax.x,Syntax.y,Syntax.p,Syntax.q]))

def converseBody : Semisentence language 3 :=
  member (pair #1 #0) (converse #2) 🡘 member (pair #0 #1) #2

def converse : coreTheory.Proof (∀¹* converseBody) :=
  OpenProof.close converseBody ((coreInstance ⟨.m11,![&2,&1,&0,zero]⟩).cast (by
    simp [CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
      QuantifierProof.openBody,converseBody,member,OperationSyntax.converse,
      pair,unordered,OperationSyntax.singleton,binary,zero,Syntax.coreBody,Syntax.memAtom,
      Syntax.f,Syntax.z,Syntax.pair,Syntax.unordered,Syntax.single,Syntax.x,Syntax.y,Syntax.p]))

end OpenTuring.Theory.NF.FiniteAxioms.QuantifierDerivations
