module
public import OpenTuring.Theory.NFU.Foundation.ApplicativeProofs
public import OpenTuring.Calculus.Applicative.FirstOrder.ReadbackModels
public import OpenTuring.Theory.NFU.Foundation.InfinityCS
public import OpenTuring.Theory.NFU.ApplicativeCantorian

/-! The optional readback equations add the full Cantorian Sets sentence to
the fixed NFU interpretation. Its ordinary proof transfer specializes to any
literal finite stock of source theorems. The pure core is available separately. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.Applicative
open FFL FFL.FirstOrder
open OpenTuring.Calculus.Applicative
open OpenTuring.SetTheory.Applicative.BooleanMembership

namespace Core
variable {A : Type} {s : Calculus.Applicative.FirstOrder.Operations A} {R : A → A → Prop}
variable (core : Calculus.Applicative.FirstOrder.CoreHolds s R)
variable (readback : Calculus.Applicative.FirstOrder.ReadbackLaws s R)
include readback

theorem models_cs :
    letI := Foundation.structureOf (IsSet (context core)) (Membership (context core))
    (Space core)↓[language] ⊧* withInfinityCS := by
  let := Foundation.structureOf (IsSet (context core)) (Membership (context core))
  apply models_withInfinityCS_iff.mpr
  refine ⟨NFU.applicative_model (context core),NFU.applicative_infinity (context core),?_⟩
  exact NFU.applicative_cantorian (context core) (core.1.split core.2.1 core.2.2.2)
    (truth_identity core) (core.1.inj s.base)
    (Calculus.Applicative.FirstOrder.Quotient.base_retrieval core.1 core.2.1 readback)
    (Calculus.Applicative.FirstOrder.Quotient.local_readback core.1 core.2.1 readback)

noncomputable def interpretedCSModel : interpretation.InterpretedModel withInfinityCS
    (Calculus.Applicative.FirstOrder.structureOf s R) where
  source := ⟨Space core,space_nonempty core,
    Foundation.structureOf (IsSet (context core)) (Membership (context core))⟩
  valid := models_cs core readback
  reading := semantics core

end Core

noncomputable def csModel
    (target : Tarski.SmallStruc Calculus.Applicative.FirstOrder.language)
    (modeled : target ⊧* Calculus.Applicative.FirstOrder.readbackTheory) :
    interpretation.InterpretedModel withInfinityCS target.struc := by
  let s := @Calculus.Applicative.FirstOrder.operationsOf target.Dom target.struc
  let R := @Calculus.Applicative.FirstOrder.relationOf target.Dom target.struc
  have same : Calculus.Applicative.FirstOrder.structureOf s R = target.struc :=
    Calculus.Applicative.FirstOrder.reconstruct target.struc
  have full : Calculus.Applicative.FirstOrder.CoreHolds s R ∧
      Calculus.Applicative.FirstOrder.ReadbackLaws s R := by
    apply (Calculus.Applicative.FirstOrder.readbackTheory_models_iff s R).mp
    rw [same]
    exact modeled
  rw [←same]
  exact Core.interpretedCSModel full.1 full.2

theorem cs_translates {p : Sentence language} (proved : withInfinityCS ⊢ p) :
    Calculus.Applicative.FirstOrder.readbackTheory ⊢ interpretation.translate p :=
  OpenTuring.FirstOrder.FormulaInterpretation.proof_of_models
    (fun target modeled => ⟨csModel target modeled⟩) proved

end OpenTuring.Theory.NFU.Foundation.Applicative
