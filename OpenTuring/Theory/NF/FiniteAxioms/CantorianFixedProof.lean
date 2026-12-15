module
public import OpenTuring.Theory.NF.FiniteAxioms.Derivations
public import OpenTuring.Theory.NF.FiniteAxioms.Coding
public import OpenTuring.FirstOrder.ProofInternalization

/-! The one fixed full-CS axiom as an actual WK40 proof.
CS is a single closed membership sentence, so its finite derivation can be
selected and quoted once. This module is optional; the pure NF compiler
and its internally iterated term proofs do not import it. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.CantorianFixedProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def sentence : Sentence language := translate OpenTuring.SetTheory.Cantorian.axiomSentence

/-- A fixed ordinary LK derivation, justified by the established exact
quotient interpretation of all forty clauses. -/
noncomputable def derivation : theory.Proof sentence :=
  Classical.choice (derives_translate OpenTuring.SetTheory.Cantorian.axiomSentence
    (OpenTuring.Logic.Membership.Theory.Derives.of_axiom
      (OpenTuring.SetTheory.Cantorian.axiom_included OpenTuring.Theory.NF.Axiom)))

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def internalized :
    theory.internalize V ⊢! (⌜sentence⌝ : Bootstrapping.Formula V language) :=
  OpenTuring.FirstOrder.ProofInternalization.theoryProof derivation

theorem proof_code :
    Bootstrapping.Proof theory ((⌜derivation⌝ : Nat) : V) (⌜sentence⌝ : V) :=
  OpenTuring.FirstOrder.ProofInternalization.numeral_proof _

end OpenTuring.Theory.NF.FiniteAxioms.CantorianFixedProof
