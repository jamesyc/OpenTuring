module
public import OpenTuring.Theory.NFU.Foundation.FixedInterpretation
public import OpenTuring.Theory.NFU.Foundation.InfinityCS
public import OpenTuring.Theory.NFU.FoundationZF

/-! Actual source proof transport into the fixed graph-type ZF universe.
The source extension is explicit. The pure NFU fixed-domain interpretation
and its templates remain independently available. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder

def fixedZFInterpretation : DirectTranslation withInfinityCS ℒₛₑₜ :=
  .ofWellDefined fixedTemplates (fixedTemplates_wellDefined.mono inferInstance)

/-- Every actual ZF theorem has an actual ordinary source derivation. This
is an external proof transfer, not an arithmetic-internal compiler. -/
theorem proves_fixed_zf {p : Sentence ℒₛₑₜ} (proof : (𝗭𝗙 : SetTheory) ⊢ p) :
    withInfinityCS ⊢ fixedZFInterpretation.translate p := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have validity := models_of_provable (inferInstance : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙) proof
  have reading := fixed_translate_evalb model p (![] : Fin 0 → model.FixedPoint)
  have result := reading.mpr validity
  change (fixedInterpretation.translate p).Evalb (![] : Fin 0 → V)
  simpa only [Matrix.empty_eq] using result

theorem fixed_zf_axiom (p : Sentence ℒₛₑₜ) (member : p ∈ (𝗭𝗙 : SetTheory)) :
    withInfinityCS ⊢ fixedZFInterpretation.translate p :=
  proves_fixed_zf (Entailment.by_axm member)

end OpenTuring.Theory.NFU.Foundation
