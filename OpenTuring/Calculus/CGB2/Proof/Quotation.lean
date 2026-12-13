module
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Quotation
public import OpenTuring.ClassicalProof.Arithmetic.Internal.EnumerationSoundness
open OpenTuring.Encoding.Pairing

@[expose] public section

namespace OpenTuring.Calculus.CGB2.Proof.Quotation
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof.Named
open OpenTuring.Calculus.CGB2.BeforeAX.Internal
variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pair (a b : Nat) : pairC A (ofNatA A a) (ofNatA A b) = ofNatA A (OpenTuring.Encoding.Pairing.Cantor.pair a b) :=
  pair_quote hPA a b

theorem imp (a b : Nat) : cIA A (ofNatA A a) (ofNatA A b) = ofNatA A (OpenTuring.ClassicalProof.Named.cI a b) := by
  simp only [cIA, OpenTuring.ClassicalProof.Named.cI, pair hPA, pa_ofNat_mul hPA, pa_ofNat_add hPA]

theorem all (x a : Nat) : cQA A (ofNatA A x) (ofNatA A a) = ofNatA A (OpenTuring.ClassicalProof.Named.cQ x a) := by
  simp only [cQA, OpenTuring.ClassicalProof.Named.cQ, pair hPA, pa_ofNat_mul hPA, pa_ofNat_add hPA]

theorem mem (x y : Nat) : cMA A (ofNatA A x) (ofNatA A y) = ofNatA A (OpenTuring.ClassicalProof.Named.cM x y) := by
  simp only [cMA, OpenTuring.ClassicalProof.Named.cM, pair hPA, pa_ofNat_mul hPA, pa_ofNat_add hPA]

theorem neq (x y : Nat) : cEA A (ofNatA A x) (ofNatA A y) = ofNatA A (OpenTuring.ClassicalProof.Named.cE x y) := by
  simp only [cEA, OpenTuring.ClassicalProof.Named.cE, pair hPA, pa_ofNat_mul hPA, pa_ofNat_add hPA]

theorem a16 (a d h : Nat) :
    cAxA16A A (ofNatA A a) (ofNatA A d) (ofNatA A h) = ofNatA A (OpenTuring.ClassicalProof.Named.cAxA16 a d h) := by
  simp only [cAxA16A, OpenTuring.ClassicalProof.Named.cAxA16, cFA, imp hPA, all hPA]

theorem a5 (a d h : Nat) :
    cAxA5'A A (ofNatA A a) (ofNatA A d) (ofNatA A h) = ofNatA A (OpenTuring.ClassicalProof.Named.cAxA5' a d h) := by
  simp only [cAxA5'A, OpenTuring.ClassicalProof.Named.cAxA5', imp hPA, all hPA]

theorem a2 (d h : Nat) :
    cAxA2A A (ofNatA A d) (ofNatA A h) = ofNatA A (OpenTuring.ClassicalProof.Named.cAxA2 d h) := by
  simp only [cAxA2A, OpenTuring.ClassicalProof.Named.cAxA2, cFA, imp hPA, all hPA, neq hPA]

theorem a7 (a d h u : Nat) :
    cAxA7A A (ofNatA A a) (ofNatA A d) (ofNatA A h) (ofNatA A u) = ofNatA A (OpenTuring.ClassicalProof.Named.cAxA7 a d h u) := by
  simp only [cAxA7A, OpenTuring.ClassicalProof.Named.cAxA7, imp hPA]

theorem gate (a d h : Nat) :
    cAxGA A (ofNatA A a) (ofNatA A d) (ofNatA A h) = ofNatA A (OpenTuring.ClassicalProof.Named.cAxG a d h) := by
  simp only [cAxGA, OpenTuring.ClassicalProof.Named.cAxG, cVMQA, OpenTuring.ClassicalProof.Named.cVMQ, cA34QA, OpenTuring.ClassicalProof.Named.cA34Q, cCoreQA, OpenTuring.ClassicalProof.Named.cCoreQ,
    cHPA, OpenTuring.ClassicalProof.Named.cHP, cHSA, OpenTuring.ClassicalProof.Named.cHS, cSubQA, OpenTuring.ClassicalProof.Named.cSubQ, cHBA, OpenTuring.ClassicalProof.Named.cHB,
    cFA, imp hPA, all hPA, mem hPA, neq hPA]

/-- Every standard Hilbert derivation has an actual arithmetic proof
certificate in every model of PA. -/
theorem proof {p : Nat} (derivation : OpenTuring.ClassicalProof.Named.CGB2Proof p) : CProofA A (ofNatA A p) := by
  induction derivation with
  | ax0 => exact cProofA_zero hPA
  | axA16 a d h => simpa only [a16 hPA] using cProofA_axA16 hPA (ofNatA A a) (ofNatA A d) (ofNatA A h)
  | axA5' a d h => simpa only [a5 hPA] using cProofA_axA5' hPA (ofNatA A a) (ofNatA A d) (ofNatA A h)
  | axA2 d h => simpa only [a2 hPA] using cProofA_axA2 hPA (ofNatA A d) (ofNatA A h)
  | axA7 a d h u hu =>
    simpa only [a7 hPA] using cProofA_axA7 hPA (a := ofNatA A a)
      (d := ofNatA A d) (h := ofNatA A h) (u := ofNatA A u) ((pa_ofNat_le_iff hPA).mpr hu)
  | axG a d h ad ah =>
    simpa only [gate hPA] using cProofA_axG hPA (a := ofNatA A a) (d := ofNatA A d) (h := ofNatA A h)
      (fun same => ad (pa_ofNat_inj hPA same)) (fun same => ah (pa_ofNat_inj hPA same))
  | mp _ _ hi ha => exact cProofA_mp hPA (by simpa only [imp hPA] using hi) ha
  | gen x _ ih => simpa only [all hPA] using cProofA_gen hPA (ofNatA A x) ih

end OpenTuring.Calculus.CGB2.Proof.Quotation
