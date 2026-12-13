module
public import OpenTuring.Calculus.SevenHead.Generic.CodeMap
public import OpenTuring.ClassicalProof.Arithmetic.Internal.Hilbert
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Proof.Logic
open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Arithmetic.Model
open OpenTuring.Calculus.SevenHead.Generic

variable {M : Type} [PAStructure M] [PAModel M]

/-- An extension of the internal native calculus, closed under its two rules. -/
structure Extension (M : Type) [PAStructure M] [PAModel M] where
  Prov : PAM M → Prop
  base {p} : CProofA (PAM M) p → Prov p
  mp {a b} : Prov (cIA (PAM M) a b) → Prov a → Prov b
  gen (x) {p} : Prov p → Prov (cQA (PAM M) x p)

/-- The native calculus supplies a portable first-order logic on all internal
codes, with no well-formedness assumption on the formula parameters. -/
noncomputable def logic (P : Extension M) : Logic (PAM M) := CommutingLogic.toLogic {
  imp := cIA (PAM M)
  mem := cMtA
  eq a b := cIA (PAM M) (cEA (PAM M) a b) (cFA (PAM M))
  all := cQA (PAM M)
  bot := cFA (PAM M)
  Prov := P.Prov
  mp ha hab := P.mp hab ha
  gen x {_} h := P.gen x h
  k a b := P.base (cProof_cK a b)
  s a b c := P.base (cProof_cS a b c)
  peirce a b := P.base (cProof_cPeirce a b)
  r2 d a h := P.base (cProof_mp (cProof_cSwap (cQA (PAM M) d a)
    (cQA (PAM M) d (cIA (PAM M) a h)) (cQA (PAM M) d h)) (cProof_cAxA1 a d h))
  h1 d h := P.base (cProof_cAxA6 d h)
  h2 d a h := P.base (cProof_axA5' a d h) }

end OpenTuring.Calculus.CGB2.Proof.Logic
