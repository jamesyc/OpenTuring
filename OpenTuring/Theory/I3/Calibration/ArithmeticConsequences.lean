module
public import OpenTuring.Theory.I3.NamedModels
public import OpenTuring.Calibration.Filters.FilterReading
public import OpenTuring.Calibration.Filters.ModelRecovery
public import OpenTuring.Theory.I3.RecoveredModel
public import OpenTuring.Arithmetic.OmegaPeano
public import OpenTuring.Logic.Membership.Soundness

open OpenTuring.Logic.Membership
@[expose] public section

open OpenTuring.Theory.I3

namespace OpenTuring.Calibration

open OpenTuring.Calculus.RelationEquations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Entailment
open OpenTuring.SquareRepresentation

theorem source_model_of_filterTheory {A : Type} [Nonempty A]
    [Tarski.Structure FilterLanguage A] [Tarski.Structure.Eq FilterLanguage A]
    (model : A↓[FilterLanguage] ⊧* filterTheory) :
    ∃ C : FilterModel A, Nonempty C.Domain ∧ OpenTuring.Theory.I3.ZFCI3Model C.mem := by
  obtain ⟨C,N,membership⟩ := named_model_of_filterTheory model
  exact ⟨C,N.operations.inhabited,membership ▸ N.recovered_model⟩

def interpretArithmetic (φ : ArithmeticSentence) : FFL.FirstOrder.Sentence FilterLanguage :=
  interpretSentence (OpenTuring.Logic.FirstOrder.readArithmetic φ)

theorem absorb_arithmetic {φ : ArithmeticSentence} (source : OpenTuring.Theory.I3.ZFCI3Provable (OpenTuring.Logic.FirstOrder.readArithmetic φ)) :
    filterTheory ⊢ interpretArithmetic φ := by
  apply Theory.Proof.complete
  apply consequence_iff_eq.mpr
  intro A _ _ _ model
  obtain ⟨C,⟨point⟩,sourceModel⟩ := source_model_of_filterTheory model
  let env := fun _ : Nat => point
  refine (interpretSentence_eval C _ (OpenTuring.Logic.FirstOrder.readArithmetic_closed φ) env).mpr ?_
  obtain ⟨Γ,axioms,proof⟩ := source
  exact OpenTuring.Logic.Membership.sound C.mem proof env (fun p hp => sourceModel p (axioms p hp) env)

end OpenTuring.Calibration
