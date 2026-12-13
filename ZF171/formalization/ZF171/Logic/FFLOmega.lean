module

public import ZF171.Internal.FFLArithmetic
public import ZF171.Logic.FoundationOmega
public import OpenTuring.SetTheory.Omega.Peano
public import OpenTuring.Theory.ZF.Foundation.Models.ZF

open OpenTuring.Logic.Membership

/-! Identify the native FFL semiring on internal ω with the arithmetic carrier
used to construct set-coded finite tape histories. -/

@[expose] public section
namespace ZF171.Logic.CraigCalibration
open OpenTuring.FirstOrder (DirectTranslation)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.Model.BinaryHistory
open scoped ZF171.FFLArithmetic
variable (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "A" => arithmeticTranslation.Model V

/-- Native evaluation of the arithmetized O'Rear refutation yields the
membership-only machine history in the same ZF model, at its own natural time. -/
theorem internalHalts_of_ffl_refutation
    (h : ZF171.FFLArithmetic.refutation.Evalb (M := A) ![]) :
    RunSemantics.InternalHalts (fun x y : V => x ∈ y) := by
  apply FoundationOmega.internalHalts_of_omega_sigma1 V (OpenTuring.SetTheory.Representation.NDSemantics.all_source_zf_axioms_valid V)
  apply (StrongHomClass.elementarilyEquivalent (L := L_arith)
    (OpenTuring.Theory.ZF.FoundationOmega.omegaEquiv V)).realize_sentence
      (sigma1Halts ZF171.Verification.candidate) |>.mp
  exact (StrongHomClass.elementarilyEquivalent (L := L_arith) (ZF171.FFLArithmetic.unwrap A)).realize_sentence
    (sigma1Halts ZF171.Verification.candidate) |>.mpr (ZF171.FFLArithmetic.halts_of_refutation A h)

end ZF171.Logic.CraigCalibration
