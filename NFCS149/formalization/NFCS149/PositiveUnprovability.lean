module
public import NFCS149.ArithmeticSentence
public import NFCS149.Nonhalting
public import OpenTuring.Theory.NF.ArithmeticSoundness

/-! The halting side of independence for the fixed membership sentence.
The precise hypothesis is standard Σ₁ soundness for the library's constructed
finite-cardinal interpretation. This module does not assert unprovability of
the negated sentence; that requires the reverse proof calibration. -/
@[expose] public section
namespace NFCS149
open OpenTuring.Theory.NF
open OpenTuring.Logic.Membership

theorem arithmeticHalting_false_of_consistent (consistent : withCS.Consistent) :
    ¬Nat ⊨ arithmeticHalting := fun trueInNat =>
  nonhalting_of_consistent consistent (arithmeticHalting_standard.mp trueInNat)

/-- The exact NF+CS theory cannot prove the literal halting sentence under
arithmetic Σ₁ soundness. -/
theorem not_derives_halting (sound : SigmaOneSound withCS) :
    ¬withCS.Derives haltingSentence.formula :=
  sound.not_derives_of_false arithmeticHalting_isSigmaOne
    (arithmeticHalting_false_of_consistent sound.consistent)

/-- Adjoining the fixed nonhalting sentence preserves consistency under the
same explicit soundness hypothesis. -/
theorem consistent_with_nonhalting (sound : SigmaOneSound withCS) :
    OpenTuring.Logic.Membership.Theory.Consistent
      (OpenTuring.Logic.AxiomSet.adjoin withCS (Neg haltingSentence.formula)) :=
  sound.consistent_adjoin_neg_of_false arithmeticHalting_isSigmaOne
    (arithmeticHalting_false_of_consistent sound.consistent)

end NFCS149
