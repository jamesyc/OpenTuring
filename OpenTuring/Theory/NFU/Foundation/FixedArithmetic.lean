module
public import OpenTuring.Theory.NFU.Foundation.FixedZF
public import OpenTuring.SetTheory.Omega.ProofTransport
public import OpenTuring.FirstOrder.DirectTranslation.ReadComposition

/-! Arithmetic for the local source printer is the existing omega
interpretation inside the actual fixed graph-type ZF universe. It therefore
uses the same internal finite ordinals as the partition formula. The
construction introduces no arithmetic-model hypothesis. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder
open OpenTuring.OmegaInterpretation
open scoped FFL.FirstOrder.Arithmetic

def fixedArithmetic : DirectTranslation withInfinityCS ℒₒᵣ :=
  fixedZFInterpretation.comp arithmeticTranslation fixed_zf_axiom

/-- Ordinary arithmetic theorem transport into the fixed source theory. -/
theorem proves_fixed_arithmetic {p : Sentence ℒₒᵣ} (proof : 𝗣𝗔 ⊢ p) :
    withInfinityCS ⊢ fixedArithmetic.translate p := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  let : V↓[language] ⊧* withInfinityCS := axioms
  apply (fixedZFInterpretation.comp_translate_iff arithmeticTranslation fixed_zf_axiom p).mpr
  exact models_of_provable axioms (proves_fixed_zf (pa_proof_to_zf proof))

/-- The canonical interpreted arithmetic model satisfies every PA axiom. -/
theorem fixedArithmetic_models_pa {V : Type*} [Nonempty V]
    [Tarski.Structure language V] [Tarski.Structure.Eq language V]
    [V↓[language] ⊧* withInfinityCS] :
    (fixedArithmetic.Model V)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := by
  constructor
  intro p member
  exact DirectTranslation.Model.translate_iff.mp
    (models_of_provable (inferInstance : V↓[language] ⊧* withInfinityCS)
      (proves_fixed_arithmetic (Entailment.by_axm member)))

end OpenTuring.Theory.NFU.Foundation
