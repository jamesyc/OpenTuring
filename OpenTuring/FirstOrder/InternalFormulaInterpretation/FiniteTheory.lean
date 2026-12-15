module
public import OpenTuring.FirstOrder.InternalFormulaInterpretation.Proofs
public import OpenTuring.FirstOrder.InternalFormulaInterpretation.Quotes
public import OpenTuring.FirstOrder.FiniteTheoryCoding
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Coding

/-! Internal proof transfer from a literal finite source theory. Only ordinary
proofs of the finitely many interpreted source sentences are needed: recognition
of each source axiom reduces it to its fixed quotation. The whole transported
proof may have nonstandard length in the arithmetic model. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalFormulaInterpretation.Templates
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.FiniteTheoryCoding
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {S T : Language} [S.Encodable] [S.LORDefinable] [T.DecidableEq] [T.Encodable] [T.LORDefinable]
variable [RelationalLanguage S V]
variable (templates : Templates S T V) (interpretation : FormulaInterpretation S T)
variable (quoted : templates.Quotes interpretation)
variable {targetTheory : Theory T} [targetTheory.Δ₁]

include quoted in
theorem finite_refutation (sentences : List (Sentence S))
    (proved : ∀ p ∈ sentences, targetTheory ⊢ interpretation.translate p) :
    letI : Theory.Δ₁ ({p | p ∈ sentences} : Theory S) := Theory.Δ₁.ofList sentences
    Provable ({p | p ∈ sentences} : Theory S) (^⊥ : V) →
      Provable targetTheory (^⊥ : V) := by
  letI : Theory.Δ₁ ({p | p ∈ sentences} : Theory S) := Theory.Δ₁.ofList sentences
  intro proof
  apply templates.refutation ?_ proof
  intro code member
  obtain ⟨p,inside,rfl⟩ := (mem_class_iff sentences code).mp member
  rw [templates.formula_quote_closed interpretation quoted]
  obtain ⟨derivation⟩ := proved p inside
  exact ⟨(⌜derivation⌝ : V),proof_of_quote_proof derivation⟩

end OpenTuring.FirstOrder.InternalFormulaInterpretation.Templates
