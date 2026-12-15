module
public import OpenTuring.Theory.NF.FiniteAxioms.CoreSatisfaction
public import OpenTuring.Theory.NF.FiniteAxioms.Interpretation

/-! Exact satisfaction of the forty literal Foundation sentences is
equivalent to the elementary law records, and hence yields full NF+CS. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
open FFL FFL.FirstOrder

variable {A : Type u} (s : Signature A)

def cantorianMeaning (env : Fin 4 → A) : CantorianClause → Prop
  | .u1a => s.member (env 1) (s.singletonImage (env 0)) → s.equal (env 1) (s.singleton (s.extract (env 1)))
  | .u1b => s.member (env 1) (s.singletonImage (env 0)) → s.member (s.extract (env 1)) (env 0)
  | .u2 => s.member (env 1) (env 0) → s.member (s.singleton (env 1)) (s.singletonImage (env 0))
  | .k1a => ¬s.flag 0 (env 0) (env 1) → s.member (s.argument0 (env 0) (env 1)) (env 1)
  | .k1b => ¬s.flag 0 (env 0) (env 1) ∧ s.member (env 2) (env 1) → ¬s.member (s.pair (s.argument0 (env 0) (env 1)) (s.singleton (env 2))) (env 0)
  | .k2a => ¬s.flag 1 (env 0) (env 1) → s.member (s.singleton0 (env 0) (env 1)) (s.singletonImage (env 1))
  | .k2b => ¬s.flag 1 (env 0) (env 1) ∧ s.member (env 2) (env 1) → ¬s.member (s.pair (env 2) (s.singleton0 (env 0) (env 1))) (env 0)
  | .k3a => ¬s.flag 2 (env 0) (env 1) → s.member (s.argument1 (env 0) (env 1)) (env 1)
  | .k3c => ¬s.flag 2 (env 0) (env 1) → s.member (s.argument2 (env 0) (env 1)) (env 1)
  | .k3s => ¬s.flag 2 (env 0) (env 1) → s.member (s.singleton1 (env 0) (env 1)) (s.singletonImage (env 1))
  | .k3t => ¬s.flag 2 (env 0) (env 1) → s.member (s.singleton2 (env 0) (env 1)) (s.singletonImage (env 1))
  | .k3p => ¬s.flag 2 (env 0) (env 1) → s.member (s.pair (s.argument1 (env 0) (env 1)) (s.singleton1 (env 0) (env 1))) (env 0)
  | .k3q => ¬s.flag 2 (env 0) (env 1) → s.member (s.pair (s.argument2 (env 0) (env 1)) (s.singleton2 (env 0) (env 1))) (env 0)
  | .k3o => ¬s.flag 2 (env 0) (env 1) ∧ ¬s.equal (s.argument1 (env 0) (env 1)) (s.argument2 (env 0) (env 1)) → s.equal (s.singleton1 (env 0) (env 1)) (s.singleton2 (env 0) (env 1))
  | .k3n => ¬s.flag 2 (env 0) (env 1) ∧ s.equal (s.argument1 (env 0) (env 1)) (s.argument2 (env 0) (env 1)) → ¬s.equal (s.singleton1 (env 0) (env 1)) (s.singleton2 (env 0) (env 1))
  | .c1 => s.flags (env 0) (env 1) ∧ s.member (env 2) (env 1) → s.member (s.pair (env 2) (s.singleton (env 2))) (s.graph (env 1) (s.singletonImage (env 1)))
  | .c2 => s.flags (env 0) (env 1) ∧ s.member (env 2) (s.graph (env 1) (s.singletonImage (env 1))) → s.member (s.first (env 2)) (env 1)
  | .c3 => s.flags (env 0) (env 1) ∧ s.member (env 2) (s.graph (env 1) (s.singletonImage (env 1))) → s.equal (env 2) (s.pair (s.first (env 2)) (s.singleton (s.first (env 2))))

theorem cantorianBody_eval (c : CantorianClause) (env : Fin 4 → A) :
    @Semiformula.Evalb language A 4 (structureOf s) env (Syntax.cantorianBody c) ↔ cantorianMeaning s env c := by
  classical
  change Semiformula.EvalAux (structureOf s) Empty.elim env (Syntax.cantorianBody c) ↔ _
  cases c <;>
    simp [Syntax.cantorianBody,Syntax.eqAtom,Syntax.memAtom,Syntax.single,Syntax.unordered,
      Syntax.pair,Syntax.first,Syntax.image,Syntax.frame,Syntax.flag,Syntax.flags,Syntax.witness,
      Syntax.f,Syntax.z,Syntax.x,Syntax.y,Syntax.p,Semiformula.EvalAux,Semiformula.neg_eq,Semiformula.neg,structureOf,
      cantorianMeaning,kuratowski,Signature.flag,Signature.flags,Signature.frame]
  all_goals tauto

theorem cantorianLaws_iff : CantorianLaws s ↔ ∀ c env, cantorianMeaning s env c := by
  constructor
  · intro laws c env
    cases c
    · exact laws.u1a _ _
    · exact laws.u1b _ _
    · exact laws.u2 _ _
    · exact laws.k1a _ _
    · exact laws.k1b _ _ _
    · exact laws.k2a _ _
    · exact laws.k2b _ _ _
    · exact laws.k3a _ _
    · exact laws.k3c _ _
    · exact laws.k3s _ _
    · exact laws.k3t _ _
    · exact laws.k3p _ _
    · exact laws.k3q _ _
    · exact laws.k3o _ _
    · exact laws.k3n _ _
    · exact laws.c1 _ _ _
    · exact laws.c2 _ _ _
    · exact laws.c3 _ _ _
  · intro h
    exact {
      u1a := fun x y => h .u1a ![x,y,s.zero,s.zero]
      u1b := fun x y => h .u1b ![x,y,s.zero,s.zero]
      u2 := fun x a => h .u2 ![x,a,s.zero,s.zero]
      k1a := fun f x => h .k1a ![f,x,s.zero,s.zero]
      k1b := fun f x y => h .k1b ![f,x,y,s.zero]
      k2a := fun f x => h .k2a ![f,x,s.zero,s.zero]
      k2b := fun f x a => h .k2b ![f,x,a,s.zero]
      k3a := fun f x => h .k3a ![f,x,s.zero,s.zero]
      k3c := fun f x => h .k3c ![f,x,s.zero,s.zero]
      k3s := fun f x => h .k3s ![f,x,s.zero,s.zero]
      k3t := fun f x => h .k3t ![f,x,s.zero,s.zero]
      k3p := fun f x => h .k3p ![f,x,s.zero,s.zero]
      k3q := fun f x => h .k3q ![f,x,s.zero,s.zero]
      k3o := fun f x => h .k3o ![f,x,s.zero,s.zero]
      k3n := fun f x => h .k3n ![f,x,s.zero,s.zero]
      c1 := fun f x a => h .c1 ![f,x,a,s.zero]
      c2 := fun f x p => h .c2 ![f,x,p,s.zero]
      c3 := fun f x p => h .c3 ![f,x,p,s.zero] }

def Satisfies : Prop :=
  ∀ c : Clause, @Semiformula.Evalb language A 0 (structureOf s) ![] (Syntax.sentence c)

theorem satisfies_iff_laws : Satisfies s ↔ CoreLaws s ∧ CantorianLaws s := by
  constructor
  · intro h
    constructor
    · apply (coreLaws_iff s).mpr
      intro c env
      exact (coreBody_eval s c env).mp (Semiformula.eval_allClosure.mp (h (.inl c)) env)
    · apply (cantorianLaws_iff s).mpr
      intro c env
      exact (cantorianBody_eval s c env).mp (Semiformula.eval_allClosure.mp (h (.inr c)) env)
  · rintro ⟨core,cs⟩ c
    apply Semiformula.eval_allClosure.mpr
    intro env
    cases c with
    | inl c => exact (coreBody_eval s c env).mpr ((coreLaws_iff s).mp core c env)
    | inr c => exact (cantorianBody_eval s c env).mpr ((cantorianLaws_iff s).mp cs c env)

theorem satisfies_iff_sentences : Satisfies s ↔
    ∀ p ∈ Syntax.sentences, @Semiformula.Evalb language A 0 (structureOf s) ![] p := by
  constructor
  · intro h p member
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp member
    exact h c
  · intro h c
    exact h _ (List.mem_map.mpr ⟨c,clauses_complete c,rfl⟩)

/-- An actual model of the displayed forty sentences yields an extensional
membership quotient satisfying every axiom of NF and the full CS sentence. -/
theorem nfCSModel_of_satisfies (h : Satisfies s) :
    ∃ (E : ((satisfies_iff_laws s).mp h).1.Space → ((satisfies_iff_laws s).mp h).1.Space → Prop), CSModel E := by
  let core := ((satisfies_iff_laws s).mp h).1
  exact ⟨core.membership,(((satisfies_iff_laws s).mp h).2).nfCSModel core⟩

end OpenTuring.Theory.NF.FiniteAxioms
