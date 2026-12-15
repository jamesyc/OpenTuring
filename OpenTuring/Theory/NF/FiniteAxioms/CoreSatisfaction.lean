module
public import OpenTuring.Theory.NF.FiniteAxioms.Syntax
public import OpenTuring.Theory.NF.FiniteAxioms.CoreInterpretation

/-! Exact satisfaction of the twenty-two pure NF clauses. Optional
Cantorian clauses are handled by the separate Satisfaction module. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
open FFL FFL.FirstOrder

variable {A : Type u} (s : Signature A)

def coreMeaning (env : Fin 4 → A) : CoreClause → Prop
  | .e1 => s.equal (env 0) (env 0)
  | .e2 => s.equal (env 0) (env 1) ∧ s.equal (env 0) (env 2) → s.equal (env 1) (env 2)
  | .e3 => s.equal (env 0) (env 1) ∧ s.equal (env 2) (env 3) ∧ s.member (env 0) (env 2) → s.member (env 1) (env 3)
  | .e4a => s.equal (env 0) (env 1) → s.equal (s.singleton (env 0)) (s.singleton (env 1))
  | .e4b => s.equal (env 0) (env 1) ∧ s.equal (env 2) (env 3) → s.equal (s.unordered (env 0) (env 2)) (s.unordered (env 1) (env 3))
  | .m1 => (s.member (s.differenceWitness (env 0) (env 1)) (env 0) ↔ s.member (s.differenceWitness (env 0) (env 1)) (env 1)) → s.equal (env 0) (env 1)
  | .m2 => s.member (env 1) (s.singleton (env 0)) ↔ s.equal (env 1) (env 0)
  | .m3 => s.member (env 2) (s.unordered (env 0) (env 1)) ↔ s.equal (env 2) (env 0) ∨ s.equal (env 2) (env 1)
  | .m4 => s.member (env 2) (s.inter (env 0) (env 1)) ↔ s.member (env 2) (env 0) ∧ s.member (env 2) (env 1)
  | .m5 => s.member (env 1) (s.compl (env 0)) ↔ ¬s.member (env 1) (env 0)
  | .m6 => s.member (s.pair (s.singleton (env 1)) (s.singleton (env 2))) (s.liftPair (env 0)) ↔ s.member (s.pair (env 1) (env 2)) (env 0)
  | .m7 => s.member (s.pair (s.singleton (s.singleton (env 1))) (s.pair (env 2) (env 3))) (s.liftSecond (env 0)) ↔ s.member (s.pair (env 1) (env 3)) (env 0)
  | .m8 => s.member (s.pair (s.singleton (s.singleton (env 1))) (s.pair (env 2) (env 3))) (s.liftFirst (env 0)) ↔ s.member (s.pair (env 1) (env 2)) (env 0)
  | .m9a => s.member (env 1) (s.rightCylinder (env 0)) → s.equal (env 1) (s.pair (s.first (env 1)) (s.second (env 1))) ∧ s.member (s.second (env 1)) (env 0)
  | .m9b => s.equal (env 1) (s.pair (env 2) (env 3)) ∧ s.member (env 3) (env 0) → s.member (env 1) (s.rightCylinder (env 0))
  | .m10a => s.member (env 1) (s.allSlice (env 0)) → s.member (s.pair (env 2) (s.singleton (env 1))) (env 0)
  | .m10b => s.member (s.pair (s.sliceWitness (env 1) (env 0)) (s.singleton (env 1))) (env 0) → s.member (env 1) (s.allSlice (env 0))
  | .m11 => s.member (s.pair (env 1) (env 2)) (s.converse (env 0)) ↔ s.member (s.pair (env 2) (env 1)) (env 0)
  | .m12a => s.member (env 0) s.singletonClass → s.equal (env 0) (s.singleton (s.extract (env 0)))
  | .m12b => s.equal (env 0) (s.singleton (env 1)) → s.member (env 0) s.singletonClass
  | .m13a => s.member (s.pair (env 0) (env 1)) s.subsetRelation ∧ s.member (env 2) (env 0) → s.member (env 2) (env 1)
  | .m13b => (s.member (s.subsetWitness (env 0) (env 1)) (env 0) → s.member (s.subsetWitness (env 0) (env 1)) (env 1)) → s.member (s.pair (env 0) (env 1)) s.subsetRelation

theorem coreBody_eval (c : CoreClause) (env : Fin 4 → A) :
    @Semiformula.Evalb language A 4 (structureOf s) env (Syntax.coreBody c) ↔ coreMeaning s env c := by
  classical
  change Semiformula.EvalAux (structureOf s) Empty.elim env (Syntax.coreBody c) ↔ _
  cases c <;>
    simp [Syntax.coreBody,Syntax.eqAtom,Syntax.memAtom,Syntax.single,Syntax.unordered,
      Syntax.pair,Syntax.first,Syntax.f,Syntax.z,Syntax.x,Syntax.y,Syntax.p,Syntax.q,
      Semiformula.EvalAux,Semiformula.neg_eq,Semiformula.neg,LogicalConnective.iff,
      structureOf,coreMeaning,kuratowski]
  all_goals tauto

theorem coreLaws_iff : CoreLaws s ↔ ∀ c env, coreMeaning s env c := by
  constructor
  · intro laws c env
    cases c
    · exact laws.e1 _
    · exact laws.e2 _ _ _
    · exact laws.e3 _ _ _ _
    · exact laws.e4a _ _
    · exact laws.e4b _ _ _ _
    · exact laws.m1 _ _
    · exact laws.m2 _ _
    · exact laws.m3 _ _ _
    · exact laws.m4 _ _ _
    · exact laws.m5 _ _
    · exact laws.m6 _ _ _
    · exact laws.m7 _ _ _ _
    · exact laws.m8 _ _ _ _
    · exact laws.m9a _ _
    · exact laws.m9b _ _ _ _
    · exact laws.m10a _ _ _
    · exact laws.m10b _ _
    · exact laws.m11 _ _ _
    · exact laws.m12a _
    · exact laws.m12b _ _
    · exact laws.m13a _ _ _
    · exact laws.m13b _ _
  · intro h
    exact {
      e1 := fun x => h .e1 ![x,s.zero,s.zero,s.zero]
      e2 := fun x y z => h .e2 ![x,y,z,s.zero]
      e3 := fun x x' y y' => h .e3 ![x,x',y,y']
      e4a := fun x y => h .e4a ![x,y,s.zero,s.zero]
      e4b := fun x x' y y' => h .e4b ![x,x',y,y']
      m1 := fun x y => h .m1 ![x,y,s.zero,s.zero]
      m2 := fun x y => h .m2 ![x,y,s.zero,s.zero]
      m3 := fun x y z => h .m3 ![x,y,z,s.zero]
      m4 := fun x y z => h .m4 ![x,y,z,s.zero]
      m5 := fun x y => h .m5 ![x,y,s.zero,s.zero]
      m6 := fun x p q => h .m6 ![x,p,q,s.zero]
      m7 := fun x p q r => h .m7 ![x,p,q,r]
      m8 := fun x p q r => h .m8 ![x,p,q,r]
      m9a := fun x p => h .m9a ![x,p,s.zero,s.zero]
      m9b := fun x p q r => h .m9b ![x,p,q,r]
      m10a := fun x p q => h .m10a ![x,p,q,s.zero]
      m10b := fun x p => h .m10b ![x,p,s.zero,s.zero]
      m11 := fun x p q => h .m11 ![x,p,q,s.zero]
      m12a := fun p => h .m12a ![p,s.zero,s.zero,s.zero]
      m12b := fun p q => h .m12b ![p,q,s.zero,s.zero]
      m13a := fun p q r => h .m13a ![p,q,r,s.zero]
      m13b := fun p q => h .m13b ![p,q,s.zero,s.zero] }

def CoreSatisfies : Prop :=
  ∀ c : CoreClause, @Semiformula.Evalb language A 0 (structureOf s) ![] (Syntax.sentence (.inl c))

theorem coreSatisfies_iff_laws : CoreSatisfies s ↔ CoreLaws s := by
  constructor
  · intro h
    apply (coreLaws_iff s).mpr
    intro c env
    exact (coreBody_eval s c env).mp (Semiformula.eval_allClosure.mp (h c) env)
  · intro core c
    apply Semiformula.eval_allClosure.mpr
    intro env
    exact (coreBody_eval s c env).mpr ((coreLaws_iff s).mp core c env)

/-- Padding all non-core operations with zero preserves and reflects WK22
satisfaction. This says nothing about satisfaction of additional clauses. -/
theorem coreSatisfies_ofCore_iff :
    CoreSatisfies (Signature.ofCore s.zero (fun i => s.function ⟨i.val,by omega⟩) s.equal s.member) ↔
      CoreSatisfies s := by
  rw [coreSatisfies_iff_laws, coreSatisfies_iff_laws, coreLaws_iff, coreLaws_iff]
  apply forall_congr'
  intro c
  cases c <;> exact Iff.rfl

/-- The core clauses alone yield a pure NF model. -/
theorem nfModel_of_coreSatisfies (h : CoreSatisfies s) :
    ∃ (E : ((coreSatisfies_iff_laws s).mp h).Space → ((coreSatisfies_iff_laws s).mp h).Space → Prop),
      SetModel E := by
  let core := (coreSatisfies_iff_laws s).mp h
  exact ⟨core.membership,core.nfModel⟩

end OpenTuring.Theory.NF.FiniteAxioms
