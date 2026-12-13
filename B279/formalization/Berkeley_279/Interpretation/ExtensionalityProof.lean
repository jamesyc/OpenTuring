module
public import OpenTuring.Calculus.CGB2.Quantifiers
public import OpenTuring.Calculus.CGB2.BeforeAX.Core
public import Berkeley_279.Source.Verified
@[expose] public section

namespace Berkeley_279.Interpretation
open OpenTuring.Calculus.CGB2
open OpenTuring.Calculus.SevenHead.Generic

private abbrev logic := extendLogic (OpenTuring.Calculus.CGB2.BeforeAX.Derives Source.extraAxioms)
  OpenTuring.Calculus.CGB2.BeforeAX.Derives.base (fun a h => .mp h a) OpenTuring.Calculus.CGB2.BeforeAX.Derives.gen

/-- The exact incoming-membership comparison in the emitted first axiom. -/
def incomingAgreement : Source.Formula :=
  .Q 2 (.I (.I (.I (.N 2 0) (.N 2 1)) (.I (.I (.N 2 1) (.N 2 0)) .F)) .F)

/-- A pure-membership consequence of the first literal matrix. Its conclusion
is the negative-membership form of `∀ z, x ∈ z → y ∈ z`. -/
def pureExtensionality : Source.Formula :=
  .I incomingAgreement (.Q 2 (.I (.N 1 2) (.N 0 2)))

/-- Eliminate the native `E` occurrence before generalizing. No semantics,
inequality-detection assumption, or substitution into an E-formula is used. -/
theorem derives_pure_extensionality : OpenTuring.Calculus.CGB2.BeforeAX.Derives Source.extraAxioms pureExtensionality.code := by
  have first : logic.Ctx [incomingAgreement.code] (cI (cE 0 1) cF) :=
    .mp .head (.thm (OpenTuring.Calculus.CGB2.BeforeAX.Derives.axiom
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have both := Logic.Ctx.mp first (.thm (OpenTuring.Calculus.CGB2.BeforeAX.Derives.base
    (proof_negativeEquality 2 0 1 (by decide) (by decide))))
  exact both.andLeft.deduction.empty

/-- Native GEN supplies the universal closure of that pure sentence. -/
theorem derives_closed_extensionality :
    OpenTuring.Calculus.CGB2.BeforeAX.Derives Source.extraAxioms (Source.Formula.Q 0 (.Q 1 pureExtensionality)).code :=
  .gen 0 (.gen 1 derives_pure_extensionality)

end Berkeley_279.Interpretation
