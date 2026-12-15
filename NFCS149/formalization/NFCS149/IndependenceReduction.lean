module
public import NFCS149.ArithmeticCompanion
public import NFCS149.PositiveUnprovability
public import OpenTuring.Theory.NF.FiniteAxioms.Derivations
public import OpenTuring.Theory.NFU.Foundation.FiniteBankTransfer
public import OpenTuring.Logic.RefutationForcing

/-! The finite-bank parameterized reduction used by final independence.

The finite-bank proof is an explicit argument throughout this module. It is
an ordinary derivation of the displayed sentence in NFU + Infinity + full CS,
not an extra axiom of NF+CS. The final Independence module supplies the
constructed library proof. The argument below composes the internal proof transports,
the literal-machine calibration, and second incompleteness. No separate
machine-calibration or provability-condition hypothesis is required.
-/
@[expose] public section
namespace NFCS149.IndependenceReduction
open _root_.FirstOrder _root_.FirstOrder.Language
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Theory.NFU.Foundation

variable (bank : withInfinityCS ⊢ FiniteSatisfaction.bankSentence)
include bank

/-- The actual finite NF+CS refutation predicate forces the literal machine
to halt internally, provided the displayed source-bank theorem is proved. -/
theorem sentence_of_finite_refutation
    {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (proof : Provable OpenTuring.Theory.NF.FiniteAxioms.theory (^⊥ : V)) :
    V↓[ℒₒᵣ] ⊧ ArithmeticCompanion.sentence :=
  ArithmeticCompanion.sentence_of_readback_refutation
    (FiniteBankTransfer.applicative_refutation bank proof)

/-- This implication ranges over every PA model, including its nonstandard
proof codes and running times. It uses the effective arithmetic companion's
own refutation predicate. -/
theorem sentence_of_companion_refutation
    {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (proof : Provable ArithmeticCompanion.theory (^⊥ : V)) :
    V↓[ℒₒᵣ] ⊧ ArithmeticCompanion.sentence :=
  sentence_of_finite_refutation bank
    (ArithmeticCompanion.internal_refutation_to_wk proof)

/-- The conditional reverse calibration also applies to ordinary finite
source proofs. Its conclusion is a halt of the actual standard blank run. -/
theorem halting_of_refutation_of_bank
    (proof : OpenTuring.Theory.NF.withCS.Derives .bot) : machine.Halts := by
  let : Fact (Nat ⊨ OpenTuring.Arithmetic.Model.PA) :=
    ⟨OpenTuring.Arithmetic.Model.nat_models_PA⟩
  let : (OpenTuring.Arithmetic.Model.OrderedCarrier Nat)↓[ℒₒᵣ] ⊧* 𝗣𝗔 :=
    OpenTuring.Arithmetic.Model.OrderedCarrier.foundation_paModel
  have finiteProof := OpenTuring.Theory.NF.FiniteAxioms.refutation_of_refutation proof
  have internalProof : Provable OpenTuring.Theory.NF.FiniteAxioms.theory
      (^⊥ : OpenTuring.Arithmetic.Model.OrderedCarrier Nat) := by
    simpa only [Sentence.quote_falsum] using
      (internalize_provability
        (V := OpenTuring.Arithmetic.Model.OrderedCarrier Nat) finiteProof)
  have truth := sentence_of_finite_refutation bank internalProof
  exact arithmeticHalting_standard.mp
    ((OpenTuring.Arithmetic.NativePA.ofBoundedSentence_ordered arithmeticHalting).mp truth)

/-- Exact external consistency calibration, conditional on the same source
bank theorem as the internal reduction. -/
theorem nonhalting_iff_consistent_of_bank :
    ¬machine.Halts ↔ OpenTuring.Theory.NF.withCS.Consistent :=
  ⟨fun absent refutation => absent (halting_of_refutation_of_bank bank refutation),
    NFCS149.nonhalting_of_consistent⟩

/-- Both implications use the literal machine and the displayed NF+CS
proof calculus; the forward implication already holds without the bank. -/
theorem halting_iff_refutable_of_bank :
    machine.Halts ↔ OpenTuring.Theory.NF.withCS.Derives .bot :=
  ⟨NFCS149.refutation_of_halting, halting_of_refutation_of_bank bank⟩

/-- Second incompleteness gives the negative unprovability direction once
the explicit finite-bank obligation has been discharged. -/
theorem not_derives_nonhalting_of_bank
    (consistent : OpenTuring.Theory.NF.withCS.Consistent) :
    ¬OpenTuring.Theory.NF.withCS.Derives
      (OpenTuring.Logic.Membership.Neg haltingSentence.formula) := by
  let : FFL.Entailment.Consistent ArithmeticCompanion.theory :=
    ArithmeticCompanion.consistent consistent
  let : 𝗣𝗔 ⪯ ArithmeticCompanion.theory := ArithmeticCompanion.extends_pa
  intro proof
  exact OpenTuring.Logic.negative_unprovable_of_refutation_forcing
    ArithmeticCompanion.theory ArithmeticCompanion.sentence
    (fun _ _ _ => sentence_of_companion_refutation bank)
    (ArithmeticCompanion.absorbs_nonhalting proof)

/-- The extension by the fixed halting sentence is consistent under the
same explicitly displayed bank and consistency premises. -/
theorem consistent_with_halting_of_bank
    (consistent : OpenTuring.Theory.NF.withCS.Consistent) :
    OpenTuring.Logic.Membership.Theory.Consistent
      (OpenTuring.Logic.AxiomSet.adjoin OpenTuring.Theory.NF.withCS
        haltingSentence.formula) :=
  OpenTuring.Logic.Membership.Theory.consistent_adjoin_iff_not_derives_neg.mpr
    (not_derives_nonhalting_of_bank bank consistent)

/-- Conditional assembly for the same fixed membership-language sentence
on both sides. The bank derivation remains a required argument. -/
theorem two_sided_independence_of_bank
    (sound : OpenTuring.Theory.NF.SigmaOneSound OpenTuring.Theory.NF.withCS) :
    ¬OpenTuring.Theory.NF.withCS.Derives haltingSentence.formula ∧
    ¬OpenTuring.Theory.NF.withCS.Derives
      (OpenTuring.Logic.Membership.Neg haltingSentence.formula) :=
  ⟨NFCS149.not_derives_halting sound,
    not_derives_nonhalting_of_bank bank sound.consistent⟩

/-- The two consistent extensions use the same fixed literal-machine
sentence. The positive-direction soundness premise is kept explicit. -/
theorem consistent_extensions_of_bank
    (sound : OpenTuring.Theory.NF.SigmaOneSound OpenTuring.Theory.NF.withCS) :
    OpenTuring.Logic.Membership.Theory.Consistent
      (OpenTuring.Logic.AxiomSet.adjoin OpenTuring.Theory.NF.withCS
        haltingSentence.formula) ∧
    OpenTuring.Logic.Membership.Theory.Consistent
      (OpenTuring.Logic.AxiomSet.adjoin OpenTuring.Theory.NF.withCS
        (OpenTuring.Logic.Membership.Neg haltingSentence.formula)) :=
  ⟨consistent_with_halting_of_bank bank sound.consistent,
    NFCS149.consistent_with_nonhalting sound⟩

end NFCS149.IndependenceReduction
