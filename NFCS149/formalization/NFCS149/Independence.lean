module
public import NFCS149.IndependenceReduction
public import OpenTuring.Theory.NFU.Foundation.FiniteBank

/-! Final consistency calibration and independence for the fixed literal
machine. The source finite-bank theorem is supplied by the shared library.
The consistency and arithmetic soundness assumptions remain explicit. -/
@[expose] public section
namespace NFCS149
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Theory.NFU.Foundation

/-- Every internal finite NF+CS refutation forces the literal machine to halt
in the same PA model, using the constructed finite satisfaction bank. -/
theorem sentence_of_finite_refutation
    {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (proof : Provable OpenTuring.Theory.NF.FiniteAxioms.theory (^⊥ : V)) :
    V↓[ℒₒᵣ] ⊧ ArithmeticCompanion.sentence :=
  IndependenceReduction.sentence_of_finite_refutation FiniteBank.proves_bank proof

/-- Internal arithmetic-companion refutations force halting for arbitrary
internal proof codes and running times. -/
theorem sentence_of_companion_refutation
    {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (proof : Provable ArithmeticCompanion.theory (^⊥ : V)) :
    V↓[ℒₒᵣ] ⊧ ArithmeticCompanion.sentence :=
  IndependenceReduction.sentence_of_companion_refutation FiniteBank.proves_bank proof

/-- An ordinary NF+CS refutation produces a halt of the actual blank run. -/
theorem halting_of_refutation
    (proof : OpenTuring.Theory.NF.withCS.Derives .bot) : machine.Halts :=
  IndependenceReduction.halting_of_refutation_of_bank FiniteBank.proves_bank proof

/-- Literal nonhalting is exactly consistency of the displayed NF+CS theory. -/
theorem nonhalting_iff_consistent :
    ¬machine.Halts ↔ OpenTuring.Theory.NF.withCS.Consistent :=
  IndependenceReduction.nonhalting_iff_consistent_of_bank FiniteBank.proves_bank

/-- Literal halting is exactly refutability in the displayed NF+CS calculus. -/
theorem halting_iff_refutable :
    machine.Halts ↔ OpenTuring.Theory.NF.withCS.Derives .bot :=
  IndependenceReduction.halting_iff_refutable_of_bank FiniteBank.proves_bank

/-- Consistency prevents NF+CS from proving the negation of its fixed
literal-machine halting sentence. -/
theorem not_derives_nonhalting
    (consistent : OpenTuring.Theory.NF.withCS.Consistent) :
    ¬OpenTuring.Theory.NF.withCS.Derives
      (OpenTuring.Logic.Membership.Neg haltingSentence.formula) :=
  IndependenceReduction.not_derives_nonhalting_of_bank FiniteBank.proves_bank consistent

/-- Under consistency, adjoining the fixed halting sentence preserves
consistency of NF+CS. -/
theorem consistent_with_halting
    (consistent : OpenTuring.Theory.NF.withCS.Consistent) :
    OpenTuring.Logic.Membership.Theory.Consistent
      (OpenTuring.Logic.AxiomSet.adjoin OpenTuring.Theory.NF.withCS
        haltingSentence.formula) :=
  IndependenceReduction.consistent_with_halting_of_bank FiniteBank.proves_bank consistent

/-- The fixed halting sentence and its negation are both unprovable under
the stated arithmetic Sigma-One soundness assumption for NF+CS. -/
theorem two_sided_independence
    (sound : OpenTuring.Theory.NF.SigmaOneSound OpenTuring.Theory.NF.withCS) :
    ¬OpenTuring.Theory.NF.withCS.Derives haltingSentence.formula ∧
    ¬OpenTuring.Theory.NF.withCS.Derives
      (OpenTuring.Logic.Membership.Neg haltingSentence.formula) :=
  IndependenceReduction.two_sided_independence_of_bank FiniteBank.proves_bank sound

/-- Both extensions use the same fixed membership-language sentence.
The arithmetic soundness assumption supplies both unprovability directions. -/
theorem consistent_extensions
    (sound : OpenTuring.Theory.NF.SigmaOneSound OpenTuring.Theory.NF.withCS) :
    OpenTuring.Logic.Membership.Theory.Consistent
      (OpenTuring.Logic.AxiomSet.adjoin OpenTuring.Theory.NF.withCS
        haltingSentence.formula) ∧
    OpenTuring.Logic.Membership.Theory.Consistent
      (OpenTuring.Logic.AxiomSet.adjoin OpenTuring.Theory.NF.withCS
        (OpenTuring.Logic.Membership.Neg haltingSentence.formula)) :=
  IndependenceReduction.consistent_extensions_of_bank FiniteBank.proves_bank sound

end NFCS149
