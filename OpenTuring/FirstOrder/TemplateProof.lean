module
public import OpenTuring.FirstOrder.FormulaInterpretation
public import Foundation.FirstOrder.LK.Basic

/-! Structural proof transport for first-order term and predicate templates.
The output derivation is built by recursion on the actual input inference
tree. Atomic identity is expanded by the library's checked identity
derivation, and quantifier rules use the proved substitution laws. No
completeness theorem, proof search, or semantic validity premise is used. -/
@[expose] public section
namespace OpenTuring.FirstOrder.FormulaInterpretation
open FFL FFL.FirstOrder
open Rewriting LawfulSyntacticRewriting

variable {source target : Language} (interpretation : FormulaInterpretation source target)

theorem shifts_image (context : LK.Sequent source) :
    (context.map interpretation.translate)⁺ = (context⁺).map interpretation.translate := by
  simp only [Rewriting.shifts,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro p _
  exact (interpretation.translate_shift p).symm

def derivation {context : LK.Sequent source} :
    LK.Derivation context → LK.Derivation (context.map interpretation.translate)
  | .identity symbol values =>
      (LK.Derivation.eta (interpretation.translate (.rel symbol values))).cast (by
        simp [translate_rel,translate_nrel])
  | .cut (Γ := first) (Δ := second) (φ := p) positive negative =>
      (LK.Derivation.cut (Γ := first.map interpretation.translate)
        (Δ := second.map interpretation.translate) (φ := interpretation.translate p)
        ((derivation positive).cast (by simp))
        ((derivation negative).cast (by simp))).cast (by simp)
  | .contraction (Γ := context) (φ := p) proof =>
      (LK.Derivation.contraction (Γ := context.map interpretation.translate)
        (φ := interpretation.translate p) ((derivation proof).cast (by simp))).cast (by simp)
  | .weakening (φ := p) proof =>
      (LK.Derivation.weakening (φ := interpretation.translate p) (derivation proof)).cast (by simp)
  | .verum => (LK.Derivation.verum).cast (by simp)
  | .or (Γ := context) (φ := p) (ψ := q) proof =>
      (LK.Derivation.or (Γ := context.map interpretation.translate)
        (φ := interpretation.translate p) (ψ := interpretation.translate q)
        ((derivation proof).cast (by simp))).cast (by simp)
  | .and (Γ := context) (φ := p) (ψ := q) first second =>
      (LK.Derivation.and (Γ := context.map interpretation.translate)
        (φ := interpretation.translate p) (ψ := interpretation.translate q)
        ((derivation first).cast (by simp))
        ((derivation second).cast (by simp))).cast (by simp)
  | .all (Γ := context) (φ := p) proof =>
      (LK.Derivation.all (Γ := context.map interpretation.translate)
        (φ := interpretation.translate p) ((derivation proof).cast (by
          simp [←interpretation.translate_free,interpretation.shifts_image]))).cast (by simp)
  | .exs (Γ := context) (φ := p) (t := term) proof =>
      (LK.Derivation.exs (Γ := context.map interpretation.translate)
        (φ := interpretation.translate p) (t := interpretation.terms.translate term)
        ((derivation proof).cast (by
          simp [interpretation.translate_subst_one]))).cast (by simp)

def imageTheory (theory : FFL.FirstOrder.Theory source) : FFL.FirstOrder.Theory target :=
  interpretation.translate '' theory

/-- Translate the actual finite axiom list and its derivation together. -/
def theoryProof {theory : FFL.FirstOrder.Theory source} {p : Sentence source}
    (proof : theory.Proof p) : (interpretation.imageTheory theory).Proof (interpretation.translate p) where
  axioms := proof.axioms.map interpretation.translate
  axioms_mem := by
    intro q member
    obtain ⟨r,used,rfl⟩ := Multiset.mem_map.mp member
    exact ⟨r,proof.axioms_mem r used,rfl⟩
  derivation := (interpretation.derivation proof.derivation).cast (by
    simp [Multiset.tilde_def,Multiset.map_map,interpretation.translate_emb])

theorem provable {theory : FFL.FirstOrder.Theory source} {p : Sentence source}
    (proof : theory ⊢ p) : interpretation.imageTheory theory ⊢ interpretation.translate p := by
  obtain ⟨proof⟩ := proof
  exact ⟨interpretation.theoryProof proof⟩

def refutation {theory : FFL.FirstOrder.Theory source} (proof : theory.Proof ⊥) :
    (interpretation.imageTheory theory).Proof ⊥ := interpretation.theoryProof proof

end OpenTuring.FirstOrder.FormulaInterpretation
