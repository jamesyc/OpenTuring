module
public import OpenTuring.Calculus.CGB2.Certificates.Theory
public import OpenTuring.Calculus.CGB2.Proof.Quotation
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Certificates.Theory
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal OpenTuring.Internal.Tait
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.Arithmetic.Model
open OpenTuring.Calculus.CGB2.Certificates.Formula
open OpenTuring.ClassicalProof.Named (CGB2Proof cI)

section PA
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance standardPAStructure : PAStructure V := OpenTuring.Arithmetic.NativePA.arithmeticStructure V
local instance standardPAModel : PAModel V := OpenTuring.Arithmetic.NativePA.model

theorem prefix_quote (premises : List Nat) (p : Nat) :
    impPrefix premises (p : V) = (premises.foldr OpenTuring.ClassicalProof.Named.cI p : Nat) := by
  induction premises with
  | nil => rfl
  | cons a rest ih =>
    have quote := congrArg PAM.raw (OpenTuring.Calculus.CGB2.Proof.Quotation.imp (modelsPA (V := V)) a (rest.foldr OpenTuring.ClassicalProof.Named.cI p))
    simpa only [impPrefix,List.foldr_cons,ih,raw_cIA,raw_ofNatA] using quote
end PA

local instance standardNatPAStructure : PAStructure Nat := OpenTuring.Arithmetic.NativePA.arithmeticStructure Nat
local instance standardNatPAModel : PAModel Nat := OpenTuring.Arithmetic.NativePA.model

/-- Standard finite Hilbert proofs provide the exact bounded certificates
used by the recursive theory; no concrete proof trace is expanded. -/
theorem certificate_of_proof (premises : List Nat) (G : OpenTuring.Arithmetic.CodeFunction) (s : Nat)
    (proof : OpenTuring.ClassicalProof.Named.CGB2Proof
      (premises.foldr OpenTuring.ClassicalProof.Named.cI (CGB2Recode.recode (chiS 0 (G.f Nat s))))) :
    ∃ witness : Nat, (certificateFormula premises G).val.Evalb ![s,witness] := by
  obtain ⟨w, checked⟩ := OpenTuring.Calculus.CGB2.Proof.Quotation.proof (modelsPA (V := Nat)) proof
  refine ⟨w.raw, (certificate_iff premises G s w.raw).mpr ?_⟩
  have equal : ofNatA (PAM Nat)
      (premises.foldr OpenTuring.ClassicalProof.Named.cI (CGB2Recode.recode (chiS 0 (G.f Nat s)))) =
      (⟨target premises G s⟩ : PAM Nat) := by
    apply PAM.ext
    rw [raw_ofNatA]
    simpa only [target, Arithmetic.natCast_nat] using
      (prefix_quote (V := Nat) premises (CGB2Recode.recode (chiS 0 (G.f Nat s)))).symm
  exact equal ▸ checked

theorem proves_of_native (L : Language) [L.Encodable] [L.LORDefinable]
    (premises : List Nat) (G : OpenTuring.Arithmetic.CodeFunction) (p : Sentence L)
    (proof : OpenTuring.ClassicalProof.Named.CGB2Proof
      (premises.foldr OpenTuring.ClassicalProof.Named.cI (CGB2Recode.recode (chiS 0 (G.f Nat (⌜p⌝ : Nat)))))) :
    theory L premises G ⊢ p := by
  obtain ⟨w, checked⟩ := certificate_of_proof premises G _ proof
  exact OpenTuring.Arithmetic.Craig.Language.proves_of_certificate L (certificates premises G) p w checked

end OpenTuring.Calculus.CGB2.Certificates.Theory
