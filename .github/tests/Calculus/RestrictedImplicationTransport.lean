module
import OpenTuring.ClassicalProof.CGB2Iso
import OpenTuring.ClassicalProof.Arithmetic.Internal.HilbertCombinators

/-! Cantor-coordinate swapping reverses the code order of 8 and 12.
Transport of guarded A7 therefore uses the *derived* unrestricted rule. -/

open OpenTuring.ClassicalProof.CGB2Iso
open OpenTuring.ClassicalProof.Named

private theorem sw_eight : sw 8 = 12 := by
  rw [sw.eq_def, dite_eq_right (by decide : ¬ 8 < 4)]
  change 4 * OpenTuring.Encoding.Pairing.Cantor.pair (sw 0) (sw 1) + 4 + 0 = 12
  rw [sw_zero, sw_one]
  decide
private theorem sw_twelve : sw 12 = 8 := by
  have h := sw_invol 8
  rwa [sw_eight] at h

example : CGB2Proof (cAxA7 (sw 0) 8 (sw 1) 12) := by
  have h := logic_of_sw
    (OpenTuring.Calculus.CGB2.CGB2Proof.axA7 0 12 1 8 (by decide))
  simpa only [OpenTuring.Calculus.CGB2.cAxA7, sw_cI_sw, sw_eight, sw_twelve, cAxA7] using h

example : OpenTuring.Calculus.CGB2.CGB2Proof
    (OpenTuring.Calculus.CGB2.cAxA7 (sw 0) 8 (sw 1) 12) := by
  have h := sw_of_logic (CGB2Proof.axA7 0 12 1 8 (by decide))
  simpa only [cAxA7, sw_cI, sw_eight, sw_twelve, OpenTuring.Calculus.CGB2.cAxA7] using h

-- The internal compiler may select a different interpretation of proof.
open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Arithmetic.Model

example {M : Type*} [PAStructure M] [PAModel M] [J : HilbertTarget M] (a b : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) a (cIA (PAM M) a b)) (cIA (PAM M) a b)) :=
  cProof_cContr a b
