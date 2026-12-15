module
public import OpenTuring.Theory.NFU.FiniteEvaluationPreparation
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.PreparedSatisfaction

/-! Bounded satisfaction in the actual NFU fixed-point universe. Every
fixed-point natural cutoff is lifted to the constructible host, where
the finite checker is satisfied, and the result is transported back by
the proved absolute finite-satisfaction interpretation. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Order
open OpenTuring.Theory.NF.FiniteAxioms
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E) (cs : OpenTuring.SetTheory.Cantorian.Axiom E)
variable (infinity : OpenTuring.SetTheory.Membership.AdjunctionInfinity E)

theorem fixed_finite_satisfaction :
    letI := model.fixed_foundationZF cs infinity
    ∀ cutoff : arithmeticTranslation.Model model.FixedPoint,
      (model.fixedSquareContext cs).PartitionProperty (10*cutoff+16).val →
      ∃ truth : model.FixedPoint, FiniteSatisfaction.Satisfied truth cutoff.val := by
  let := model.fixed_foundationZF cs infinity
  let : (ConstructiblePoint (∅ : model.FixedPoint))↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf (∅ : model.FixedPoint)
  intro cutoff partition
  obtain ⟨inner,same,height⟩ := model.fixed_evaluation_cutoff cs infinity cutoff
  obtain ⟨admission,host,admissionReading,hostReading,top,_nonzero,prepared⟩ :=
    model.fixed_finite_evaluation_preparation cs infinity inner (height.symm ▸ partition)
  obtain ⟨truth,satisfied⟩ := Evaluation.MarkerColors.prepared_satisfaction
    (constructibleLadder (V := model.FixedPoint)) top (model.fixedSquareContext cs)
    (fun _ _ => Iff.rfl)
    (fun point ordinal => ordinal_in_class (∅ : model.FixedPoint) ordinal.toOrdinal)
    (ordinal_in_class (∅ : model.FixedPoint) (Ordinal.ω : Ordinal model.FixedPoint))
    hostReading inner admissionReading prepared
  have translated := model.fixed_satisfaction_of_inner cs infinity truth inner.val satisfied
  rw [same] at translated
  exact ⟨truth.val,translated⟩

end OpenTuring.Theory.NFU.SetModel
