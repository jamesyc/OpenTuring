module
public import OpenTuring.FirstOrder.OpenProof

/-! Derived propositional and quantifier rules for explicit open theory proofs. -/
@[expose] public section
namespace OpenTuring.FirstOrder.OpenProof
open FFL FFL.FirstOrder
open Rewriting LawfulSyntacticRewriting

variable {L : Language} {theory : FFL.FirstOrder.Theory L}

def specializeLaw (p : Semiproposition L 1) (term : SyntacticTerm L) :
    OpenProof theory ((∀¹ p) 🡒 p/[term]) where
  axioms := 0
  allowed := by simp
  derivation :=
    (LK.Derivation.or (Γ := 0) (φ := ∼(∀¹ p)) (ψ := p/[term])
      ((LK.Derivation.exs (Γ := ⦃p/[term]⦄) (φ := ∼p) (t := term)
        ((LK.Derivation.eta (p/[term])).cast (by simp))).cast (by simp [add_comm]))).cast (by
          simp [Semiformula.imp_eq])

def exsConsequent {antecedent : Proposition L} {p : Semiproposition L 1}
    (term : SyntacticTerm L) (proof : OpenProof theory (antecedent 🡒 p/[term])) :
    OpenProof theory (antecedent 🡒 ∃¹ p) where
  axioms := proof.axioms
  allowed := proof.allowed
  derivation :=
    let expanded : LK.Derivation
        (LK.Sequent.embed (∼proof.axioms) + ⦃∼antecedent,p/[term]⦄) :=
      orInvert (proof.derivation.cast (by simp [Semiformula.imp_eq]))
    let introduced := LK.Derivation.exs
      (Γ := LK.Sequent.embed (∼proof.axioms) + ⦃∼antecedent⦄) (φ := p) (t := term)
      (expanded.cast (by abel))
    (LK.Derivation.or (Γ := LK.Sequent.embed (∼proof.axioms))
      (φ := ∼antecedent) (ψ := ∃¹ p) (introduced.cast (by abel))).cast (by
        simp [Semiformula.imp_eq])

def exsAntecedent {consequent : Proposition L} {p : Semiproposition L 1}
    (proof : OpenProof theory (p.free 🡒 consequent.shift)) :
    OpenProof theory ((∃¹ p) 🡒 consequent) where
  axioms := proof.axioms
  allowed := proof.allowed
  derivation :=
    let expanded : LK.Derivation
        (LK.Sequent.embed (∼proof.axioms) + ⦃∼p.free,consequent.shift⦄) :=
      orInvert (proof.derivation.cast (by simp [Semiformula.imp_eq]))
    let generalized := LK.Derivation.all
      (Γ := LK.Sequent.embed (∼proof.axioms) + ⦃consequent⦄) (φ := ∼p)
      (expanded.cast (by simp [Rewriting.shifts,LK.Sequent.embed,Multiset.map_map,Multiset.map_add]; abel))
    (LK.Derivation.or (Γ := LK.Sequent.embed (∼proof.axioms))
      (φ := ∼(∃¹ p)) (ψ := consequent) (generalized.cast (by simp; abel))).cast (by
        simp [Semiformula.imp_eq])

variable [L.DecidableEq] {p q r : Proposition L}

def curry (proof : OpenProof theory ((p ⋏ q) 🡒 r)) :
    OpenProof theory (p 🡒 (q 🡒 r)) :=
  template (p 🡒 (q 🡒 r)) [⟨_,proof⟩]
    (fun i => match i with | 0 => p | 1 => q | _ => r)
    [(PropositionalTemplate.Formula.atom 0).implies ((PropositionalTemplate.Formula.atom 1).implies (.atom 2)),
      ((PropositionalTemplate.Formula.and (.atom 0) (.atom 1)).implies (.atom 2)).neg]
    (by simp [PropositionalTemplate.Formula.meaning,PropositionalTemplate.Formula.neg,
      PropositionalTemplate.Formula.implies,Semiformula.imp_eq]) 48 (by decide)

def impTrans (first : OpenProof theory (p 🡒 q)) (second : OpenProof theory (q 🡒 r)) :
    OpenProof theory (p 🡒 r) :=
  template (p 🡒 r) [⟨_,first⟩,⟨_,second⟩]
    (fun i => match i with | 0 => p | 1 => q | _ => r)
    [(PropositionalTemplate.Formula.atom 0).implies (.atom 2),
      ((PropositionalTemplate.Formula.atom 0).implies (.atom 1)).neg,
      ((PropositionalTemplate.Formula.atom 1).implies (.atom 2)).neg]
    (by simp [PropositionalTemplate.Formula.meaning,PropositionalTemplate.Formula.neg,
      PropositionalTemplate.Formula.implies,Semiformula.imp_eq]) 48 (by decide)

def andIntro (left : OpenProof theory p) (right : OpenProof theory q) :
    OpenProof theory (p ⋏ q) :=
  template (p ⋏ q) [⟨_,left⟩,⟨_,right⟩]
    (fun i => if i = 0 then p else q) [.and (.atom 0) (.atom 1),.natom 0,.natom 1]
    (by simp [PropositionalTemplate.Formula.meaning]) 24 (by decide)

def andLeft (proof : OpenProof theory (p ⋏ q)) : OpenProof theory p :=
  template p [⟨_,proof⟩] (fun i => if i = 0 then p else q)
    [.atom 0,(PropositionalTemplate.Formula.and (.atom 0) (.atom 1)).neg]
    (by simp [PropositionalTemplate.Formula.meaning,PropositionalTemplate.Formula.neg]) 24 (by decide)

def andRight (proof : OpenProof theory (p ⋏ q)) : OpenProof theory q :=
  template q [⟨_,proof⟩] (fun i => if i = 0 then p else q)
    [.atom 1,(PropositionalTemplate.Formula.and (.atom 0) (.atom 1)).neg]
    (by simp [PropositionalTemplate.Formula.meaning,PropositionalTemplate.Formula.neg]) 24 (by decide)

def iffIntro (forward : OpenProof theory (p 🡒 q)) (backward : OpenProof theory (q 🡒 p)) :
    OpenProof theory (p 🡘 q) :=
  (andIntro forward backward).cast (by rfl)

end OpenTuring.FirstOrder.OpenProof
