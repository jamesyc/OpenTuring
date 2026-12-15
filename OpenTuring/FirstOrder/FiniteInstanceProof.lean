module
public import OpenTuring.FirstOrder.QuantifierProof
public import OpenTuring.FirstOrder.PropositionalProof
public import OpenTuring.FirstOrder.PropositionalTemplate

/-! Assembly of actual theory proofs from finitely many axiom instances.
The input lists the scoped axiom bodies and the terms used to instantiate
them. Quantifier introduction restores the original closed axioms; no
semantic consequence or completeness theorem enters this construction. -/
@[expose] public section
namespace OpenTuring.FirstOrder.FiniteInstanceProof
open FFL FFL.FirstOrder
open Rewriting LawfulSyntacticRewriting

structure Instance (L : Language) where
  arity : Nat
  body : Semisentence L arity
  values : Fin arity → SyntacticTerm L

namespace Instance
variable {L : Language}
def sentence (instanceData : Instance L) : Sentence L := ∀¹* instanceData.body
def opened (instanceData : Instance L) : Proposition L :=
  Rew.embSubsts instanceData.values ▹ instanceData.body
def closed (instanceData : Instance L) : Proposition L := Rewriting.emb instanceData.sentence
end Instance

variable {L : Language}

def openedContext (instances : List (Instance L)) : LK.Sequent L :=
  (instances.map (fun instanceData => ∼instanceData.opened) : List (Proposition L))

def closedContext (instances : List (Instance L)) : LK.Sequent L :=
  (instances.map (fun instanceData => ∼instanceData.closed) : List (Proposition L))

def axioms (instances : List (Instance L)) : Multiset (Sentence L) :=
  (instances.map Instance.sentence : List (Sentence L))

theorem closedContext_eq (instances : List (Instance L)) :
    closedContext instances = LK.Sequent.embed (∼axioms instances) := by
  simp [closedContext,axioms,LK.Sequent.embed,Multiset.tilde_def,Instance.closed,
    List.map_map,Function.comp_def]

/-- Discharge every displayed term instance into its original universally
closed axiom by explicit existential rules on the negated side. -/
def discharge {context : LK.Sequent L} : (instances : List (Instance L)) →
    LK.Derivation (context + openedContext instances) →
    LK.Derivation (context + closedContext instances)
  | [], proof => proof
  | instanceData :: tail, proof =>
      let tailProof := discharge (context := context + ⦃∼instanceData.opened⦄) tail
        (proof.cast (by
          simp only [openedContext,List.map_cons,←Multiset.cons_coe,←Multiset.add_atom_eq_cons]
          abel))
      (QuantifierProof.closeAssumption (context := context + closedContext tail)
        instanceData.body instanceData.values (tailProof.cast (by
          change (context + ⦃∼instanceData.opened⦄) + closedContext tail =
            (context + closedContext tail) + ⦃∼instanceData.opened⦄
          abel))).cast (by
            simp only [closedContext,List.map_cons,←Multiset.cons_coe,←Multiset.add_atom_eq_cons]
            change (context + ↑(tail.map fun i => ∼i.closed)) + ⦃∼instanceData.closed⦄ = _
            abel)

def sequent {n : Nat} (p : Semisentence L n) (instances : List (Instance L)) :
    List (Proposition L) := QuantifierProof.openBody p :: instances.map (fun i => ∼i.opened)

/-- Assemble the finite axiom list, explicit instance discharge, and actual
universal introduction into the library's native theory-proof structure. -/
def ofInstances {theory : FFL.FirstOrder.Theory L} {n : Nat}
    (p : Semisentence L n) (instances : List (Instance L))
    (allowed : ∀ i ∈ instances, i.sentence ∈ theory)
    (proof : LK.Derivation (sequent p instances : Multiset (Proposition L))) :
    theory.Proof (∀¹* p) where
  axioms := axioms instances
  axioms_mem := by
    intro q member
    obtain ⟨i,used,rfl⟩ := List.mem_map.mp (show q ∈ instances.map Instance.sentence from member)
    exact allowed i used
  derivation :=
    let discharged := discharge (context := ⦃QuantifierProof.openBody p⦄) instances
      (proof.cast (by
        simp only [sequent,openedContext,←Multiset.cons_coe,←Multiset.add_atom_eq_cons]
        abel))
    let ready := discharged.cast (Γ := LK.Sequent.embed (∼axioms instances) +
      ⦃QuantifierProof.openBody p⦄) (by rw [closedContext_eq]; abel)
    (QuantifierProof.closeConclusion p ready).cast (by
      simp [LK.Sequent.embed,Multiset.map_add,add_comm])

/-- Build a finite propositional instance proof and restore all quantifiers. -/
def propositional [L.DecidableEq] {theory : FFL.FirstOrder.Theory L} {n : Nat}
    (p : Semisentence L n) (instances : List (Instance L))
    (allowed : ∀ i ∈ instances, i.sentence ∈ theory) (fuel : Nat)
    (success : PropositionalProof.check fuel [] (sequent p instances) = true) :
    theory.Proof (∀¹* p) :=
  ofInstances p instances allowed (PropositionalProof.checked fuel _ success)

/-- Instantiate a checked numbered-atom template before restoring the
quantifiers on the concrete axiom instances. -/
def template [L.DecidableEq] {theory : FFL.FirstOrder.Theory L} {n : Nat}
    (p : Semisentence L n) (instances : List (Instance L))
    (allowed : ∀ i ∈ instances, i.sentence ∈ theory)
    (atoms : Nat → Proposition L) (formulas : List PropositionalTemplate.Formula)
    (meaning : formulas.map (PropositionalTemplate.Formula.meaning atoms) = sequent p instances)
    (fuel : Nat) (checked : PropositionalTemplate.check fuel [] formulas = true) :
    theory.Proof (∀¹* p) :=
  ofInstances p instances allowed ((PropositionalTemplate.build atoms fuel formulas checked).cast
    (congrArg (fun list : List (Proposition L) => (list : Multiset (Proposition L))) meaning))

end OpenTuring.FirstOrder.FiniteInstanceProof
