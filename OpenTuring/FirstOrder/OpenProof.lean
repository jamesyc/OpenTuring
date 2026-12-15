module
public import OpenTuring.FirstOrder.QuantifierProof
public import OpenTuring.FirstOrder.PropositionalTemplate

/-! Actual proofs with free variables and closed theory assumptions.
The finite axiom multiset and the LK inference tree remain explicit. This
provides the compositional operations needed by syntax-to-proof compilers. -/
@[expose] public section
namespace OpenTuring.FirstOrder
open FFL FFL.FirstOrder
open Rewriting LawfulSyntacticRewriting

structure OpenProof {L : Language} (theory : FFL.FirstOrder.Theory L)
    (conclusion : Proposition L) where
  axioms : Multiset (Sentence L)
  allowed : ∀ p ∈ axioms, p ∈ theory
  derivation : LK.Derivation (LK.Sequent.embed (∼axioms) + ⦃conclusion⦄)

namespace OpenProof
variable {L : Language} {theory : FFL.FirstOrder.Theory L}

abbrev cast {p q : Proposition L} (proof : OpenProof theory p) (same : p = q) :
    OpenProof theory q := same ▸ proof

def ofTheory {p : Sentence L} (proof : theory.Proof p) :
    OpenProof theory (Rewriting.emb p) where
  axioms := proof.axioms
  allowed := proof.axioms_mem
  derivation := LK.Derivation.cast proof.derivation (by
    simp [LK.Sequent.embed,add_comm])

def toTheory {p : Sentence L} (proof : OpenProof theory (Rewriting.emb p)) :
    theory.Proof p where
  axioms := proof.axioms
  axioms_mem := proof.allowed
  derivation := proof.derivation.cast (by
    simp [LK.Sequent.embed,add_comm])

def axiomInstance {n : Nat} (p : Semisentence L n) (allowed : (∀¹* p) ∈ theory)
    (values : Fin n → SyntacticTerm L) :
    OpenProof theory (Rew.embSubsts values ▹ p) where
  axioms := ⦃∀¹* p⦄
  allowed := by simpa using allowed
  derivation := (QuantifierProof.closeAssumption p values
    (LK.Derivation.eta (Rew.embSubsts values ▹ p))).cast (by
      simp [LK.Sequent.embed,Multiset.tilde_def,QuantifierProof.emb_existsClosure,add_comm])

def close {n : Nat} (p : Semisentence L n) (proof : OpenProof theory (QuantifierProof.openBody p)) :
    theory.Proof (∀¹* p) where
  axioms := proof.axioms
  axioms_mem := proof.allowed
  derivation := (QuantifierProof.closeConclusion p proof.derivation).cast (by
    simp [LK.Sequent.embed,add_comm])

def rewrite {p : Proposition L} (proof : OpenProof theory p) (values : Nat → SyntacticTerm L) :
    OpenProof theory (Rew.rewrite values ▹ p) where
  axioms := proof.axioms
  allowed := proof.allowed
  derivation := (proof.derivation.rewrite values).cast (by
    simp [LK.Sequent.embed,Multiset.map_map])

def modusPonens {p q : Proposition L} (implication : OpenProof theory (p 🡒 q))
    (premise : OpenProof theory p) : OpenProof theory q where
  axioms := implication.axioms + premise.axioms
  allowed := Multiset.forall_mem_add.mpr ⟨implication.allowed,premise.allowed⟩
  derivation := (OneSidedLK.modusPonens implication.derivation premise.derivation).cast (by
    simp [LK.Sequent.embed,Multiset.tilde_def,Multiset.map_add])

def all {p : Semiproposition L 1} (proof : OpenProof theory p.free) :
    OpenProof theory (∀¹ p) where
  axioms := proof.axioms
  allowed := proof.allowed
  derivation := LK.Derivation.all (proof.derivation.cast (by simp))

def exs {p : Semiproposition L 1} (term : SyntacticTerm L)
    (proof : OpenProof theory (p/[term])) : OpenProof theory (∃¹ p) where
  axioms := proof.axioms
  allowed := proof.allowed
  derivation := LK.Derivation.exs proof.derivation

def specialize {p : Semiproposition L 1} (proof : OpenProof theory (∀¹ p))
    (term : SyntacticTerm L) : OpenProof theory (p/[term]) where
  axioms := proof.axioms
  allowed := proof.allowed
  derivation := (LK.Derivation.cut (Γ := LK.Sequent.embed (∼proof.axioms))
    (Δ := ⦃p/[term]⦄) (φ := ∀¹ p) proof.derivation
    ((LK.Derivation.exs (Γ := ⦃p/[term]⦄) (φ := ∼p) (t := term)
      ((LK.Derivation.eta (p/[term])).cast (by simp))).cast (by simp))).cast (by simp)

/-- Invert one disjunction by a cut against its explicit two-branch identity
derivation. It works without inspecting the proof that produced the disjunction. -/
def orInvert {context : LK.Sequent L} {p q : Proposition L}
    (proof : LK.Derivation (context + ⦃p ⋎ q⦄)) : LK.Derivation (context + ⦃p,q⦄) := by
  have negative : LK.Derivation (⦃p,q⦄ + ⦃∼(p ⋎ q)⦄) :=
    (LK.Derivation.and (Γ := ⦃p,q⦄) (φ := ∼p) (ψ := ∼q)
      ((LK.Derivation.eta p).weakening (φ := q)).cast
      ((LK.Derivation.eta q).weakening (φ := p)).cast).cast (by simp)
  exact LK.Derivation.cut proof negative

/-- Move a universal quantifier past an antecedent which does not contain
the eigenvariable. Closed theory assumptions remain fixed by the shift. -/
def allConsequent {antecedent : Proposition L} {p : Semiproposition L 1}
    (proof : OpenProof theory (antecedent.shift 🡒 p.free)) :
    OpenProof theory (antecedent 🡒 ∀¹ p) where
  axioms := proof.axioms
  allowed := proof.allowed
  derivation :=
    let expanded : LK.Derivation
        (LK.Sequent.embed (∼proof.axioms) + ⦃∼antecedent.shift,p.free⦄) :=
      orInvert (proof.derivation.cast (by simp [Semiformula.imp_eq]))
    let generalized := LK.Derivation.all
      (Γ := LK.Sequent.embed (∼proof.axioms) + ⦃∼antecedent⦄) (φ := p)
      (expanded.cast (by simp [Rewriting.shifts,LK.Sequent.embed,Multiset.map_map,Multiset.map_add]; abel))
    (LK.Derivation.or (Γ := LK.Sequent.embed (∼proof.axioms))
      (φ := ∼antecedent) (ψ := ∀¹ p) (generalized.cast (by abel))).cast (by
        simp [Semiformula.imp_eq])

abbrev Fact (theory : FFL.FirstOrder.Theory L) := Σ p : Proposition L, OpenProof theory p

def factsContext (facts : List (Fact theory)) : LK.Sequent L :=
  (facts.map fun fact => ∼fact.1 : List (Proposition L))

def factsAxioms : List (Fact theory) → Multiset (Sentence L)
  | [] => 0
  | fact::tail => fact.2.axioms + factsAxioms tail

theorem factsAllowed (facts : List (Fact theory)) :
    ∀ p ∈ factsAxioms facts, p ∈ theory := by
  induction facts with
  | nil => simp [factsAxioms]
  | cons fact tail ih =>
    exact Multiset.forall_mem_add.mpr ⟨fact.2.allowed,ih⟩

/-- Substitute actual proofs for a finite list of local premises. -/
def cutFacts {context : LK.Sequent L} : (facts : List (Fact theory)) →
    LK.Derivation (context + factsContext facts) →
    LK.Derivation (context + LK.Sequent.embed (∼factsAxioms facts))
  | [],proof => proof.cast (by simp [factsContext,factsAxioms])
  | fact::tail,proof =>
      let substituted := LK.Derivation.cut fact.2.derivation
        (Γ := LK.Sequent.embed (∼fact.2.axioms)) (Δ := context + factsContext tail)
        (φ := fact.1) (proof.cast (by
          simp only [factsContext,List.map_cons,←Multiset.cons_coe,←Multiset.add_atom_eq_cons]
          abel))
      (cutFacts (context := context + LK.Sequent.embed (∼fact.2.axioms)) tail
        (substituted.cast (by abel))).cast (by
          simp [factsAxioms,Multiset.tilde_def,LK.Sequent.embed,Multiset.map_add,add_assoc])

/-- Compose already derived facts by a checked finite propositional template. -/
def template [L.DecidableEq] (p : Proposition L) (facts : List (Fact theory))
    (atoms : Nat → Proposition L) (formulas : List PropositionalTemplate.Formula)
    (meaning : formulas.map (PropositionalTemplate.Formula.meaning atoms) =
      p :: facts.map (fun fact => ∼fact.1))
    (fuel : Nat) (checked : PropositionalTemplate.check fuel [] formulas = true) :
    OpenProof theory p where
  axioms := factsAxioms facts
  allowed := factsAllowed facts
  derivation := (cutFacts (context := ⦃p⦄) facts
    ((PropositionalTemplate.build atoms fuel formulas checked).cast (by
      rw [meaning]
      simp [factsContext,←Multiset.cons_coe,←Multiset.add_atom_eq_cons,add_comm]))).cast (by abel)

end OpenProof
end OpenTuring.FirstOrder
