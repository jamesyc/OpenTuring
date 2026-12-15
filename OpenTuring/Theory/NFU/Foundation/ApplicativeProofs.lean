module
public import OpenTuring.Theory.NFU.Foundation.ApplicativeModel
public import OpenTuring.FirstOrder.FormulaInterpretation.Proofs

/-! Actual ordinary proofs of the fixed NFU-with-Infinity interpretation
in the finite applicative core. This uses the proved quotient semantics and
ordinary completeness; no translation of internal proofs is asserted here. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.Applicative
open FFL FFL.FirstOrder
open OpenTuring.Calculus.Applicative

namespace Core
variable {A : Type} {s : Calculus.Applicative.FirstOrder.Operations A} {R : A → A → Prop}
variable (core : Calculus.Applicative.FirstOrder.CoreHolds s R)

noncomputable def interpretedModel : interpretation.InterpretedModel (withInfinity theory)
    (Calculus.Applicative.FirstOrder.structureOf s R) where
  source := ⟨Space core,space_nonempty core,
    Foundation.structureOf (SetTheory.Applicative.BooleanMembership.IsSet (context core))
      (SetTheory.Applicative.BooleanMembership.Membership (context core))⟩
  valid := models_infinity core
  reading := semantics core

end Core

noncomputable def coreModel
    (target : Tarski.SmallStruc Calculus.Applicative.FirstOrder.language)
    (modeled : target ⊧* Calculus.Applicative.FirstOrder.coreTheory) :
    interpretation.InterpretedModel (withInfinity theory) target.struc := by
  let s := @Calculus.Applicative.FirstOrder.operationsOf target.Dom target.struc
  let R := @Calculus.Applicative.FirstOrder.relationOf target.Dom target.struc
  have same : Calculus.Applicative.FirstOrder.structureOf s R = target.struc :=
    Calculus.Applicative.FirstOrder.reconstruct target.struc
  have core : Calculus.Applicative.FirstOrder.CoreHolds s R := by
    apply (Calculus.Applicative.FirstOrder.coreTheory_models_iff s R).mp
    rw [same]
    exact modeled
  rw [←same]
  exact Core.interpretedModel core

theorem core_translates {p : Sentence language} (proved : withInfinity theory ⊢ p) :
    Calculus.Applicative.FirstOrder.coreTheory ⊢ interpretation.translate p :=
  OpenTuring.FirstOrder.FormulaInterpretation.proof_of_models
    (fun target modeled => ⟨coreModel target modeled⟩) proved

end OpenTuring.Theory.NFU.Foundation.Applicative
