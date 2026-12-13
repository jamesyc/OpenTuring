module

public import ZF171.Interpretation.WitnessHulls
public import ZF171.Enumeration.Result
public import OpenTuring.ClassicalProof.CGB2Iso
public import OpenTuring.Theory.ZF.ORear.StandardSoundness

@[expose] public section
namespace ZF171.StandardCGB2

open OpenTuring.ClassicalProof.Named OpenTuring.Theory.ZF.ORear

export OpenTuring.Theory.ZF.ORear (rules_sound witnessHull)

/-- Every raw derivation is true in the standard cumulative hierarchy. -/
theorem standard_sound {n : Nat} (deriv : CGB2Proof n) (s : Nat → ZFSet.{0}) :
    Holds (fun x y : ZFSet.{0} => x ∈ y) s (cgbDec n) :=
  OpenTuring.Theory.ZF.ORear.standard_sound deriv s

/-- A blank-tape halting computation would derive the code of falsity. -/
theorem direct_nonhalting : ¬ ZF171.Halts := by
  intro h
  exact not_cgb2Inconsistent
    (OpenTuring.ClassicalProof.CGB2Iso.cGB2Inconsistent_iff.mp
      (ZF171.Verification.halts_iff_cgb2.mp h))

end ZF171.StandardCGB2
