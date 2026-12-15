module
public import OpenTuring.Theory.NF.FiniteAxioms.CoreDerivations

/-! An actual finite LK derivation of extensionality. The Skolem difference
term from m1 supplies the two existential witnesses in the negation of the
two subset premises. No quotient-model argument is used here. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.CoreDerivations
open FFL FFL.FirstOrder
open Rewriting LawfulSyntacticRewriting
open OpenTuring.FirstOrder

def extensionalityBody : Semisentence language 2 :=
  (∀¹ (member #0 #2 🡒 member #0 #1)) 🡒
    ((∀¹ (member #0 #1 🡒 member #0 #2)) 🡒 equal #1 #0)

def extensionalityInstance : CoreInstance := ⟨.m1,![&1,&0,&0,&0]⟩

def extensionalityInstances : List (FiniteInstanceProof.Instance language) :=
  [extensionalityInstance.toInstance]

def extensionalityTemplate : List TemplateFormula :=
  [(((PropositionalTemplate.Formula.atom 0).iff (PropositionalTemplate.Formula.atom 1)).implies (PropositionalTemplate.Formula.atom 2)).neg,
    .atom 2,((PropositionalTemplate.Formula.atom 0).implies (PropositionalTemplate.Formula.atom 1)).neg,
    ((PropositionalTemplate.Formula.atom 1).implies (PropositionalTemplate.Formula.atom 0)).neg]

def extensionalityOpen : LK.Derivation
    (FiniteInstanceProof.sequent extensionalityBody extensionalityInstances :
      Multiset (Proposition language)) := by
  let a : Semiproposition language 1 := member #0 &1 🡒 member #0 &0
  let b : Semiproposition language 1 := member #0 &0 🡒 member #0 &1
  let witness : SyntacticTerm language := .func (FunctionSymbol.binary 12) ![&1,&0]
  let conclusion : Proposition language := equal &1 &0
  let negative : Proposition language := ∼extensionalityInstance.toInstance.opened
  let flat : List (Proposition language) :=
    [negative,conclusion,(∼a)/[witness],(∼b)/[witness]]
  let atoms : Nat → Proposition language := fun i => match i with
    | 0 => member witness &1
    | 1 => member witness &0
    | _ => conclusion
  have negative_eq : negative = ∼((member witness &1 🡘 member witness &0) 🡒 conclusion) := by
    simp [negative,extensionalityInstance,CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
      Syntax.coreBody,Syntax.memAtom,Syntax.eqAtom,Syntax.f,Syntax.x,Syntax.y,witness,
      conclusion,equal,member]
  have flatProof : LK.Derivation (flat : Multiset (Proposition language)) :=
    (PropositionalTemplate.build atoms 64 extensionalityTemplate (by decide)).cast (by
      apply congrArg (fun list : List (Proposition language) => (list : Multiset (Proposition language)))
      dsimp only [flat]
      rw [negative_eq]
      simp [extensionalityTemplate,PropositionalTemplate.Formula.meaning,
        PropositionalTemplate.Formula.neg,PropositionalTemplate.Formula.implies,
        PropositionalTemplate.Formula.iff,atoms,conclusion,a,b,witness,
        equal,member,Semiformula.imp_eq,LogicalConnective.iff,Rewriting.subst])
  have first : LK.Derivation ⦃negative,conclusion,(∼b)/[witness],∃¹ ∼a⦄ :=
    (LK.Derivation.exs (Γ := ⦃negative,conclusion,(∼b)/[witness]⦄)
      (φ := ∼a) (t := witness) (flatProof.cast (by
        change ⦃negative,conclusion,(∼a)/[witness],(∼b)/[witness]⦄ = _
        abel))).cast (by abel)
  have second : LK.Derivation ⦃negative,conclusion,∃¹ ∼a,∃¹ ∼b⦄ :=
    (LK.Derivation.exs (Γ := ⦃negative,conclusion,∃¹ ∼a⦄)
      (φ := ∼b) (t := witness) (first.cast (by abel))).cast (by abel)
  have inner : LK.Derivation ⦃negative,∃¹ ∼a,(∃¹ ∼b) ⋎ conclusion⦄ :=
    (LK.Derivation.or (Γ := ⦃negative,∃¹ ∼a⦄) (φ := ∃¹ ∼b) (ψ := conclusion)
      (second.cast (by abel))).cast (by abel)
  have outer : LK.Derivation ⦃negative,(∃¹ ∼a) ⋎ ((∃¹ ∼b) ⋎ conclusion)⦄ :=
    (LK.Derivation.or (Γ := ⦃negative⦄) (φ := ∃¹ ∼a) (ψ := (∃¹ ∼b) ⋎ conclusion)
      (inner.cast (by abel))).cast (by abel)
  exact outer.cast (by
    change ⦃negative,(∃¹ ∼a) ⋎ ((∃¹ ∼b) ⋎ conclusion)⦄ =
      ⦃QuantifierProof.openBody extensionalityBody,negative⦄
    have opened : QuantifierProof.openBody extensionalityBody =
        (∃¹ ∼a) ⋎ ((∃¹ ∼b) ⋎ conclusion) := by
      simp [QuantifierProof.openBody,extensionalityBody,a,b,conclusion,
        equal,member,Rew.q_embSubsts,Semiformula.imp_eq]
    rw [opened]
    abel)

def extensionality : coreTheory.Proof (∀¹* extensionalityBody) :=
  FiniteInstanceProof.ofInstances extensionalityBody extensionalityInstances (by
    intro instanceData member
    have same : instanceData = extensionalityInstance.toInstance := List.mem_singleton.mp member
    subst instanceData
    exact extensionalityInstance.allowed) extensionalityOpen

end OpenTuring.Theory.NF.FiniteAxioms.CoreDerivations
