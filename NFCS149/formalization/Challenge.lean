module

public import NFCS149.Boot
public import NFCS149.Commands
public import NFCS149.Nonhalting
public import NFCS149.PositiveUnprovability
public import NFCS149.ModelCompleteness
public import NFCS149.Independence

/-! Public comparison contracts for the literal machine, its standard and
internal numerical calibration, exact NF+CS consistency calibration, and
both independence directions under the stated logical assumptions. -/

@[expose] public section
namespace NFCS149

/-- The checked finite-run contract. -/
theorem verified_prefix (k : Nat) (bound : k ≤ 431118) :
    ¬ machine.HaltsIn k OpenTuring.Machine.Binary.Terminal.Config.init :=
  no_halt_through_boot bound

/-- Source-language completeness for universally detecting command words. -/
theorem verified_source_search :
    Calculus.Generated 2 ↔ ∃ word : OpenTuring.Search.ProofCommands.Word,
      ∀ s : OpenTuring.Search.ProofCommands.State, Commands.SourceHit s word :=
  Commands.source_detection_iff

/-- The actual blank-start machine halts exactly when the source calculus
has a finite derivation of its alarm value. -/
theorem verified_calibration : machine.Halts ↔ Calculus.Generated 2 :=
  halts_iff_generated_two

/-- Consistency of the displayed NF+CS theory implies literal nonhalting. -/
theorem verified_nonhalting
    (consistent : OpenTuring.Logic.Membership.Theory.Consistent OpenTuring.Theory.NF.withCS) :
    ¬machine.Halts := nonhalting_of_consistent consistent

/-- The displayed theory cannot prove the fixed halting sentence under the
explicit arithmetic soundness hypothesis for its constructed interpretation. -/
theorem verified_positive_unprovability
    (sound : OpenTuring.Theory.NF.SigmaOneSound OpenTuring.Theory.NF.withCS) :
    ¬OpenTuring.Theory.NF.withCS.Derives haltingSentence.formula :=
  not_derives_halting sound

open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model in
/-- The literal machine and the independent numerical proof predicate agree
inside every PA model, including nonstandard proofs and running times. -/
theorem verified_internal_calibration {A : Type} [L_arith.Structure A] (model : A ⊨ PA) :
    (A ⊨ OpenTuring.Arithmetic.Model.BinaryHistory.sigma1Halts machine) ↔
      ModelProofs.Generated (OpenTuring.Arithmetic.Model.ofNatA A 2) :=
  internal_halts_iff_generated_two model

/-- Exact calibration against consistency of the displayed NF+CS theory. -/
theorem verified_consistency_calibration :
    ¬machine.Halts ↔ OpenTuring.Theory.NF.withCS.Consistent :=
  nonhalting_iff_consistent

/-- Exact calibration against refutation in the displayed NF+CS calculus. -/
theorem verified_refutation_calibration :
    machine.Halts ↔ OpenTuring.Theory.NF.withCS.Derives .bot :=
  halting_iff_refutable

/-- Consistency alone gives the negative unprovability direction. -/
theorem verified_negative_unprovability
    (consistent : OpenTuring.Theory.NF.withCS.Consistent) :
    ¬OpenTuring.Theory.NF.withCS.Derives
      (OpenTuring.Logic.Membership.Neg haltingSentence.formula) :=
  not_derives_nonhalting consistent

/-- Both directions concern the same fixed halting sentence, with the
arithmetic Sigma-One soundness assumption explicit. -/
theorem verified_independence
    (sound : OpenTuring.Theory.NF.SigmaOneSound OpenTuring.Theory.NF.withCS) :
    ¬OpenTuring.Theory.NF.withCS.Derives haltingSentence.formula ∧
    ¬OpenTuring.Theory.NF.withCS.Derives
      (OpenTuring.Logic.Membership.Neg haltingSentence.formula) :=
  two_sided_independence sound

/-- Each extension by the fixed sentence or its negation is consistent
under the stated arithmetic soundness assumption. -/
theorem verified_consistent_extensions
    (sound : OpenTuring.Theory.NF.SigmaOneSound OpenTuring.Theory.NF.withCS) :
    OpenTuring.Logic.Membership.Theory.Consistent
      (OpenTuring.Logic.AxiomSet.adjoin OpenTuring.Theory.NF.withCS
        haltingSentence.formula) ∧
    OpenTuring.Logic.Membership.Theory.Consistent
      (OpenTuring.Logic.AxiomSet.adjoin OpenTuring.Theory.NF.withCS
        (OpenTuring.Logic.Membership.Neg haltingSentence.formula)) :=
  consistent_extensions sound

end NFCS149
