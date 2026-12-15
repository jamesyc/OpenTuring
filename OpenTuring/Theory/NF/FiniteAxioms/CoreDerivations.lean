module
public import OpenTuring.Theory.NF.FiniteAxioms.Theory
public import OpenTuring.FirstOrder.FiniteInstanceProof

/-! Concrete syntactic derivations from the twenty-two core clauses.
The proof terms list their actual axiom instances, construct propositional
LK branches, and restore the original universal axioms by quantifier rules.
They do not use the extensional quotient or a completeness theorem. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.CoreDerivations
open FFL FFL.FirstOrder
open OpenTuring.FirstOrder

structure CoreInstance where
  clause : CoreClause
  values : Fin 4 → SyntacticTerm language

abbrev CoreInstance.toInstance (instanceData : CoreInstance) : FiniteInstanceProof.Instance language :=
  ⟨4,Syntax.coreBody instanceData.clause,instanceData.values⟩

theorem CoreInstance.allowed (instanceData : CoreInstance) :
    instanceData.toInstance.sentence ∈ coreTheory := by
  change Syntax.sentence (.inl instanceData.clause) ∈ coreSentences
  exact List.mem_map.mpr ⟨instanceData.clause,coreClauses_complete _,rfl⟩

def propositional {n : Nat} (p : Semisentence language n) (instances : List CoreInstance)
    (fuel : Nat)
    (success : PropositionalProof.check fuel []
      (FiniteInstanceProof.sequent p (instances.map CoreInstance.toInstance)) = true) :
    coreTheory.Proof (∀¹* p) :=
  FiniteInstanceProof.propositional p (instances.map CoreInstance.toInstance) (by
    intro instanceData member
    obtain ⟨source,_,rfl⟩ := List.mem_map.mp member
    exact source.allowed) fuel success

def equal {ξ : Type u} {n : Nat} (x y : Semiterm language ξ n) : Semiformula language ξ n :=
  .rel RelationSymbol.equal ![x,y]

def member {ξ : Type u} {n : Nat} (x y : Semiterm language ξ n) : Semiformula language ξ n :=
  .rel RelationSymbol.member ![x,y]

def reflexivityBody : Semisentence language 1 := equal #0 #0
def symmetryBody : Semisentence language 2 := equal #1 #0 🡒 equal #0 #1
def transitivityBody : Semisentence language 3 :=
  equal #2 #1 🡒 (equal #1 #0 🡒 equal #2 #0)
def membershipBody : Semisentence language 4 :=
  equal #3 #1 🡒 (equal #2 #0 🡒 (member #3 #2 🡒 member #1 #0))

abbrev TemplateFormula := PropositionalTemplate.Formula

def fromTemplate {n : Nat} (p : Semisentence language n) (instances : List CoreInstance)
    (atoms : Nat → Proposition language) (formulas : List TemplateFormula)
    (meaning : formulas.map (PropositionalTemplate.Formula.meaning atoms) =
      FiniteInstanceProof.sequent p (instances.map CoreInstance.toInstance))
    (fuel : Nat) (checked : PropositionalTemplate.check fuel [] formulas = true) :
    coreTheory.Proof (∀¹* p) :=
  FiniteInstanceProof.template p (instances.map CoreInstance.toInstance) (by
    intro instanceData member
    obtain ⟨source,_,rfl⟩ := List.mem_map.mp member
    exact source.allowed) atoms formulas meaning fuel checked

def reflexivityTemplate : List TemplateFormula := [.atom 0,.natom 0]

def symmetryAtoms : Nat → Proposition language
  | 0 => equal &1 &0
  | 1 => equal &0 &1
  | _ => equal &1 &1

def symmetryTemplate : List TemplateFormula :=
  [(PropositionalTemplate.Formula.atom 0).implies (PropositionalTemplate.Formula.atom 1),.natom 2,
    ((PropositionalTemplate.Formula.and (PropositionalTemplate.Formula.atom 0) (PropositionalTemplate.Formula.atom 2)).implies (PropositionalTemplate.Formula.atom 1)).neg]

def transitivityAtoms : Nat → Proposition language
  | 0 => equal &2 &1
  | 1 => equal &1 &0
  | 2 => equal &2 &0
  | 3 => equal &2 &2
  | _ => equal &1 &2

def transitivityTemplate : List TemplateFormula :=
  [(PropositionalTemplate.Formula.atom 0).implies ((PropositionalTemplate.Formula.atom 1).implies (PropositionalTemplate.Formula.atom 2)),.natom 3,
    ((PropositionalTemplate.Formula.and (PropositionalTemplate.Formula.atom 0) (PropositionalTemplate.Formula.atom 3)).implies (PropositionalTemplate.Formula.atom 4)).neg,
    ((PropositionalTemplate.Formula.and (PropositionalTemplate.Formula.atom 4) (PropositionalTemplate.Formula.atom 1)).implies (PropositionalTemplate.Formula.atom 2)).neg]

def membershipAtoms : Nat → Proposition language
  | 0 => equal &3 &1
  | 1 => equal &2 &0
  | 2 => member &3 &2
  | _ => member &1 &0

def membershipTemplate : List TemplateFormula :=
  [(PropositionalTemplate.Formula.atom 0).implies ((PropositionalTemplate.Formula.atom 1).implies ((PropositionalTemplate.Formula.atom 2).implies (PropositionalTemplate.Formula.atom 3))),
    ((PropositionalTemplate.Formula.and (PropositionalTemplate.Formula.atom 0) (.and (PropositionalTemplate.Formula.atom 1) (PropositionalTemplate.Formula.atom 2))).implies (PropositionalTemplate.Formula.atom 3)).neg]

/-- The native equality predicate is reflexive, by the literal e1 clause. -/
def reflexivity : coreTheory.Proof (∀¹* reflexivityBody) :=
  fromTemplate reflexivityBody [⟨.e1,![&0,&0,&0,&0]⟩] (fun _ => equal &0 &0)
    reflexivityTemplate (by
      simp [reflexivityTemplate,PropositionalTemplate.Formula.meaning,
        FiniteInstanceProof.sequent,QuantifierProof.openBody,reflexivityBody,equal,
        CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
        Syntax.coreBody,Syntax.eqAtom,Syntax.x]) 16 (by decide)

/-- Symmetry uses e1 and the displayed common-left-argument e2 clause. -/
def symmetry : coreTheory.Proof (∀¹* symmetryBody) :=
  fromTemplate symmetryBody
    [⟨.e1,![&1,&0,&0,&0]⟩,⟨.e2,![&1,&0,&1,&0]⟩]
    symmetryAtoms symmetryTemplate (by
      simp [symmetryTemplate,symmetryAtoms,PropositionalTemplate.Formula.meaning,
        PropositionalTemplate.Formula.neg,PropositionalTemplate.Formula.implies,
        FiniteInstanceProof.sequent,QuantifierProof.openBody,symmetryBody,equal,
        CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
        Syntax.coreBody,Syntax.eqAtom,Syntax.x,Syntax.y,Syntax.p,Semiformula.imp_eq]) 32 (by decide)

/-- Transitivity first reverses the first equality, then applies e2. -/
def transitivity : coreTheory.Proof (∀¹* transitivityBody) :=
  fromTemplate transitivityBody
    [⟨.e1,![&2,&0,&0,&0]⟩,⟨.e2,![&2,&1,&2,&0]⟩,⟨.e2,![&1,&2,&0,&0]⟩]
    transitivityAtoms transitivityTemplate (by
      simp [transitivityTemplate,transitivityAtoms,PropositionalTemplate.Formula.meaning,
        PropositionalTemplate.Formula.neg,PropositionalTemplate.Formula.implies,
        FiniteInstanceProof.sequent,QuantifierProof.openBody,transitivityBody,equal,
        CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
        Syntax.coreBody,Syntax.eqAtom,Syntax.x,Syntax.y,Syntax.p,Semiformula.imp_eq]) 64 (by decide)

/-- Membership congruence is the curried form of the literal e3 clause. -/
def membership : coreTheory.Proof (∀¹* membershipBody) :=
  fromTemplate membershipBody [⟨.e3,![&3,&1,&2,&0]⟩] membershipAtoms membershipTemplate (by
    simp [membershipTemplate,membershipAtoms,PropositionalTemplate.Formula.meaning,
      PropositionalTemplate.Formula.neg,PropositionalTemplate.Formula.implies,
      FiniteInstanceProof.sequent,QuantifierProof.openBody,membershipBody,equal,member,
      CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
      Syntax.coreBody,Syntax.eqAtom,Syntax.memAtom,Syntax.x,Syntax.y,Syntax.p,Syntax.q,
      Semiformula.imp_eq]) 32 (by decide)

end OpenTuring.Theory.NF.FiniteAxioms.CoreDerivations
