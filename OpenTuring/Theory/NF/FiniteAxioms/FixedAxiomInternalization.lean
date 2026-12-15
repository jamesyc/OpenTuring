module
public import OpenTuring.Theory.NF.FiniteAxioms.FixedAxiomDerivations
public import OpenTuring.Theory.NF.FiniteAxioms.Coding
public import OpenTuring.FirstOrder.ProofInternalization

/-! Internal proof values for the five fixed NF axiom templates.
The universal proofs may be specialized with arbitrary internal term codes;
the terms need not be quotations of standard external syntax. The uniform
comprehension compiler and arbitrary-source-proof transport are separate. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.FixedAxiomInternalization
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def compile (certificate : AxiomCertificate)
    (fixed : FixedAxiomDerivations.isFixed certificate = true) :
    coreTheory.internalize V ⊢!
      (⌜translate (FixedAxiomDerivations.sourceSentence certificate
        (FixedAxiomDerivations.check_of_fixed certificate fixed))⌝ : Bootstrapping.Formula V language) :=
  OpenTuring.FirstOrder.ProofInternalization.theoryProof (FixedAxiomDerivations.compile certificate fixed)

/-- The fixed derivation's standard code is a valid proof in every IΣ₁ model. -/
theorem proof_code (certificate : AxiomCertificate)
    (fixed : FixedAxiomDerivations.isFixed certificate = true) :
    Bootstrapping.Proof coreTheory
      ((⌜FixedAxiomDerivations.compile certificate fixed⌝ : Nat) : V)
      (⌜translate (FixedAxiomDerivations.sourceSentence certificate
        (FixedAxiomDerivations.check_of_fixed certificate fixed))⌝ : V) :=
  OpenTuring.FirstOrder.ProofInternalization.numeral_proof _

noncomputable def reflexivity (t : Bootstrapping.Term V language) :
    coreTheory.internalize V ⊢!
      (⌜CoreDerivations.reflexivityBody⌝ : Bootstrapping.Semiformula V language 1).subst ![t] :=
  TProof.specialize (by
    simpa [allClosure_succ] using
      (OpenTuring.FirstOrder.ProofInternalization.theoryProof (V := V) CoreDerivations.reflexivity)) t

noncomputable def symmetry (t u : Bootstrapping.Term V language) :
    coreTheory.internalize V ⊢!
      (⌜CoreDerivations.symmetryBody⌝ : Bootstrapping.Semiformula V language 2).subst ![t,u] :=
  TProof.specialize₂ (by
    simpa [allClosure_succ] using
      (OpenTuring.FirstOrder.ProofInternalization.theoryProof (V := V) CoreDerivations.symmetry)) t u

noncomputable def transitivity (t u v : Bootstrapping.Term V language) :
    coreTheory.internalize V ⊢!
      (⌜CoreDerivations.transitivityBody⌝ : Bootstrapping.Semiformula V language 3).subst ![t,u,v] :=
  TProof.specialize₃ (by
    simpa [allClosure_succ] using
      (OpenTuring.FirstOrder.ProofInternalization.theoryProof (V := V) CoreDerivations.transitivity)) t u v

noncomputable def membership (t u v w : Bootstrapping.Term V language) :
    coreTheory.internalize V ⊢!
      (⌜CoreDerivations.membershipBody⌝ : Bootstrapping.Semiformula V language 4).subst ![t,u,v,w] :=
  TProof.specialize₄ (by
    simpa [allClosure_succ] using
      (OpenTuring.FirstOrder.ProofInternalization.theoryProof (V := V) CoreDerivations.membership)) t u v w

noncomputable def extensionality (t u : Bootstrapping.Term V language) :
    coreTheory.internalize V ⊢!
      (⌜CoreDerivations.extensionalityBody⌝ : Bootstrapping.Semiformula V language 2).subst ![t,u] :=
  TProof.specialize₂ (by
    simpa [allClosure_succ] using
      (OpenTuring.FirstOrder.ProofInternalization.theoryProof (V := V) CoreDerivations.extensionality)) t u

end OpenTuring.Theory.NF.FiniteAxioms.FixedAxiomInternalization
