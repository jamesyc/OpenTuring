module
public import OpenTuring.Theory.NF.FiniteAxioms.RelationDerivations
public import OpenTuring.Theory.NF.FiniteAxioms.Coding
public import OpenTuring.FirstOrder.ProofInternalization.FiniteTemplate

/-! The finite relation stock at arbitrary internal term codes.
The twenty-four external derivations are fixed once. The substitutions here
are the library's internal syntactic substitutions, including for arguments
whose codes are nonstandard in the arithmetic model. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.RelationRule
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem arity_le_four (rule : RelationRule) : rule.arity ≤ 4 := by
  cases rule <;> decide

/-- A checked internal proof of a relation identity at the supplied terms. -/
noncomputable def instantiate (rule : RelationRule)
    (arguments : Fin rule.arity → Bootstrapping.Term V language) :
    coreTheory.internalize V ⊢!
      (⌜rule.body⌝ : Bootstrapping.Semiformula V language rule.arity).subst arguments :=
  OpenTuring.FirstOrder.ProofInternalization.finiteTemplate rule.body rule.derivation
    arguments rule.arity_le_four

/-- The fixed closed derivation is accepted by the internal proof checker. -/
theorem proof_code (rule : RelationRule) :
    Bootstrapping.Proof coreTheory ((⌜rule.derivation⌝ : Nat) : V) (⌜rule.sentence⌝ : V) :=
  OpenTuring.FirstOrder.ProofInternalization.numeral_proof _

end OpenTuring.Theory.NF.FiniteAxioms.RelationRule
