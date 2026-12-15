module
public import Foundation.FirstOrder.LK.Basic

/-! Explicit quantifier inference trees for scoped proof templates.
These constructions instantiate universally closed assumptions and close
free-variable conclusions by the existing LK quantifier rules. -/
@[expose] public section
namespace OpenTuring.FirstOrder.QuantifierProof
open FFL FFL.FirstOrder
open Rewriting LawfulSyntacticRewriting TransitiveRewriting

variable {L : Language}

theorem subst_embSubsts_cons {n : Nat} (p : Semisentence L (n + 1))
    (values : Fin (n + 1) → SyntacticTerm L) :
    (Rew.embSubsts (#0 :> fun i => Rew.bShift (values i.succ)) ▹ p)/[values 0] =
      Rew.embSubsts values ▹ p := by
  change Rew.subst ![values 0] ▹ (Rew.embSubsts _ ▹ p) = _
  rw [←comp_app,Rew.subst_comp_embSubsts]
  congr 2
  apply congrArg Rew.embSubsts
  funext i
  cases i using Fin.cases <;> simp

theorem emb_existsClosure {n : Nat} (p : Semisentence L n) :
    Rewriting.emb (ξ := Nat) (∃¹* p) = ∃¹* Rewriting.emb (ξ := Nat) p := by
  induction n with
  | zero => rfl
  | succ n ih => simp [exsClosure_succ,ih]

/-- Package substituted witnesses into the existential closure, one actual
existential inference at a time. -/
def existsClose {context : LK.Sequent L} : {n : Nat} → (p : Semisentence L n) →
    (values : Fin n → SyntacticTerm L) →
    LK.Derivation (context + ⦃Rew.embSubsts values ▹ p⦄) →
    LK.Derivation (context + ⦃Rewriting.emb (∃¹* p)⦄)
  | 0, p, values, proof => proof.cast (by simp)
  | n + 1, p, values, proof =>
      existsClose (∃¹ p) (fun i => values i.succ)
        ((LK.Derivation.exs (Γ := context)
          (φ := Rew.embSubsts (#0 :> fun i => Rew.bShift (values i.succ)) ▹ p)
          (t := values 0) (proof.cast (by rw [subst_embSubsts_cons]))).cast (by
            simp [Rew.q_embSubsts,Function.comp_def]))

/-- Replace a negated instance by the corresponding negated universal axiom. -/
def closeAssumption {context : LK.Sequent L} {n : Nat} (p : Semisentence L n)
    (values : Fin n → SyntacticTerm L)
    (proof : LK.Derivation (context + ⦃∼(Rew.embSubsts values ▹ p)⦄)) :
    LK.Derivation (context + ⦃∼Rewriting.emb (∀¹* p)⦄) :=
  (existsClose (context := context) (∼p) values (proof.cast (by simp))).cast (by
    simp [emb_existsClosure])

/-- Bind the first `n` free variables in a conclusion. The side context is
an actual finite list of closed sentences, so every eigenvariable is fresh. -/
def generalize {context : Multiset (Sentence L)} {p : Proposition L}
    (proof : LK.Derivation (LK.Sequent.embed context + ⦃p⦄)) :
    (n : Nat) → LK.Derivation
      (LK.Sequent.embed context + ⦃∀¹* Rew.fixitr 0 n ▹ p⦄)
  | 0 => proof.cast (by simp)
  | n + 1 =>
      (LK.Derivation.all (Γ := LK.Sequent.embed context)
        (φ := Rew.fix ▹ (∀¹* Rew.fixitr 0 n ▹ p))
        ((generalize proof n).cast (by simp))).cast (by rw [allClosure_fixitr])

def openBody {n : Nat} (p : Semisentence L n) : Proposition L :=
  Rew.embSubsts (fun i => &(i.val)) ▹ p

theorem fixitr_openBody {n : Nat} (p : Semisentence L n) :
    Rew.cast (Nat.zero_add n) ▹ (Rew.fixitr 0 n ▹ openBody p) =
      Rewriting.emb (ξ := Nat) p := by
  unfold openBody Rewriting.emb
  rw [←comp_app,←comp_app]
  congr 2
  ext i
  · simp [Rew.comp_app,Rew.fixitr_fvar,i.isLt]
  · exact Empty.elim i

theorem allClosure_cast {n m : Nat} (h : n = m) (p : Semiproposition L n) :
    (∀¹* Rew.cast h ▹ p) = ∀¹* p := by
  subst m
  simp

/-- Universally close a scoped conclusion using its explicit free-variable
opening, while retaining the same closed assumptions. -/
def closeConclusion {context : Multiset (Sentence L)} {n : Nat} (p : Semisentence L n)
    (proof : LK.Derivation (LK.Sequent.embed context + ⦃openBody p⦄)) :
    LK.Derivation (LK.Sequent.embed context + ⦃Rewriting.emb (∀¹* p)⦄) :=
  (generalize proof n).cast (by
    rw [←allClosure_cast (Nat.zero_add n),fixitr_openBody,Rewriting.emb_allClosure])

end OpenTuring.FirstOrder.QuantifierProof
