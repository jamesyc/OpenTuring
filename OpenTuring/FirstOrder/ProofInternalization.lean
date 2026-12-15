module
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Coding

/-! Reuse the library's proof quotation as a typed internal proof value.
The source is an actual external derivation. This interface does not assert
that arbitrary internally coded source derivations have been translated. -/
@[expose] public section
namespace OpenTuring.FirstOrder.ProofInternalization
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.DecidableEq] [L.Encodable] [L.LORDefinable]
variable {T : FFL.FirstOrder.Theory L} [T.Δ₁]

/-- Quote an actual external theory proof into any model of IΣ₁. -/
noncomputable def theoryProof {p : Sentence L} (proof : T.Proof p) :
    T.internalize V ⊢! (⌜p⌝ : Bootstrapping.Formula V L) :=
  (LK2.Derivation.typedQuote V proof.toProof2).cast (by
    simp only [LK2.Derivation.Sequent.typed_quote_singleton,Sequent.insert_empty_eq_singleton]
    rfl)

theorem numeral_proof {p : Sentence L} (proof : T.Proof p) :
    Bootstrapping.Proof T ((⌜proof⌝ : Nat) : V) (⌜p⌝ : V) := by
  rw [coe_quote_proof_eq]
  exact proof_of_quote_proof proof

end OpenTuring.FirstOrder.ProofInternalization
