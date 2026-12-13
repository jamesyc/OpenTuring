module
public import OpenTuring.Calculus.CGB2.Certificates.Transport
public import OpenTuring.Calculus.CGB2.Proof.Tait
public import OpenTuring.Calculus.SevenHead.Internal.Tait.Padding
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Certificates.Theory
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.Arithmetic.Model
open OpenTuring.Internal OpenTuring.Internal.Tait

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAStructure V := OpenTuring.Arithmetic.NativePA.arithmeticStructure V
local instance : PAModel V := OpenTuring.Arithmetic.NativePA.model

/-- Craig axioms, including nonstandard padding, are actual native theorems.
The only extension-specific input discharges the finite closed premises. -/
theorem native_axioms (premises : List Nat) (P : OpenTuring.Calculus.CGB2.Proof.Logic.Extension V)
    (defined : ℒₒᵣ-predicate (fun x : V => P.Prov ⟨x⟩))
    (discharge : ∀ p : PAM V,
      CProofA (PAM V) ((premises.map (ofNatA (PAM V))).foldr (cIA (PAM V)) p) → P.Prov p) :
    ∀ p ∈ (setTheory premises).Δ₁Class (V := V), ∀ m,
      P.Prov (OpenTuring.Calculus.CGB2.Proof.Tait.encode (chiS m p)) := by
  intro p hp m
  obtain ⟨s, _, n, _, rfl, hs, _, closed, checked⟩ :=
    (OpenTuring.Arithmetic.Craig.Language.paddedAxiom_iff ℒₛₑₜ (certificates premises OpenTuring.Arithmetic.CodeFunction.identity) p).mp hp
  have cert := (certificate_iff premises OpenTuring.Arithmetic.CodeFunction.identity s n).mp checked
  have pure : CProofA (PAM V)
      ((premises.map (ofNatA (PAM V))).foldr (cIA (PAM V)) (OpenTuring.Calculus.CGB2.Proof.Tait.encode (chiS 0 s))) := by
    have equal : (⟨target premises OpenTuring.Arithmetic.CodeFunction.identity s⟩ : PAM V) =
        (premises.map (ofNatA (PAM V))).foldr (cIA (PAM V)) (OpenTuring.Calculus.CGB2.Proof.Tait.encode (chiS 0 s)) :=
      PAM.ext (prefix_raw premises (OpenTuring.Calculus.CGB2.Proof.Tait.encode (chiS 0 s)))
    exact equal ▸ (show CProofA (PAM V) ⟨target premises OpenTuring.Arithmetic.CodeFunction.identity s⟩ from ⟨⟨n⟩,cert⟩)
  let L := OpenTuring.Calculus.CGB2.Proof.Tait.intLogic P defined
  have left : L.Pr (chiS 0 s) := (L.pr_iff _).mpr (discharge _ pure)
  have right := L.verums n
  have joined := L.conjunction left right
  rw [chiS_closed (by simp [hs.isUFormula,(IsSemiformula.qqVerums (n := 0) n).isUFormula])
    closed m,chiS_conjunction hs.isUFormula (IsSemiformula.qqVerums (n := 0) n).isUFormula]
  exact (L.pr_iff _).mp joined

end OpenTuring.Calculus.CGB2.Certificates.Theory
