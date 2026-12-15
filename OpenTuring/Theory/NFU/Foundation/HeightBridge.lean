module
public import OpenTuring.Theory.NFU.Foundation.FiniteSatisfaction
public import OpenTuring.Theory.NFU.Foundation.PolynomialFacts

/-! The fixed polynomial height used by the finite-bank sentence and the
closed graph used by the internal numeral calculator denote the same number.
These are actual source theorems; no finite-bank existence is assumed. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.HeightBridge
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation OpenTuring.Arithmetic.Interpretation
open PartitionNumerals

def heightSentence : Sentence language :=
  “∀ marker cutoff height,
    !FiniteSatisfaction.numberDef cutoff → !FiniteSatisfaction.numberDef height →
    (!FiniteSatisfaction.heightDef height cutoff ↔
      !(closedGraph fixedNumeralInterpretation FiniteSatisfaction.heightTerm) height marker cutoff)”

def predicateSplitSentence : Sentence language :=
  “∀ x, !predicateDef x → !FiniteSatisfaction.numberDef x ∧ !PartitionSyntax.partitionDef x”

section Semantics
variable {V : Type} [Nonempty V] [ambient : Tarski.Structure language V]
variable [Tarski.Structure.Eq language V]
variable (model : NFU.SetModel (setPredicate ambient) (membership ambient))
variable (cs : OpenTuring.SetTheory.Cantorian.Axiom (membership ambient))
variable (infinity : OpenTuring.SetTheory.Membership.AdjunctionInfinity (membership ambient))
variable [model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model model.FixedPoint

include model cs infinity

omit [model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem number_has_number (x : V) (inside : FiniteSatisfaction.numberDef.Evalb ![x]) :
    ∃ number : N, number.val.val = x := by
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  change fixedArithmetic.domain.val ![x] at inside
  exact ((fixedArithmeticReading model cs infinity).domain x).mp inside

omit cs infinity in
theorem height_value (cutoff height : N) :
    FiniteSatisfaction.heightDef.Evalb ![height.val.val,cutoff.val.val] ↔
      height.val.val = (FiniteSatisfaction.heightTerm.val ![cutoff] Empty.elim).val.val := by
  have graph := NF.FiniteAxioms.FiniteSatisfaction.graph_value
    (V := model.FixedPoint) FiniteSatisfaction.heightTerm ![cutoff] height.val
  have normalized : (arithmeticTranslation.varEqual FiniteSatisfaction.heightTerm).Evalb
      ![height.val,cutoff.val] ↔
        height.val = (FiniteSatisfaction.heightTerm.val ![cutoff] Empty.elim).val := by
    simpa only [height.dom, true_and, Matrix.vec_single_eq_const] using graph
  exact (fixed_translate_two model (arithmeticTranslation.varEqual FiniteSatisfaction.heightTerm)
    height.val cutoff.val).trans (normalized.trans ⟨congrArg Subtype.val, Subtype.ext⟩)

theorem height_graph (marker : V) (cutoff height : N) :
    FiniteSatisfaction.heightDef.Evalb ![height.val.val,cutoff.val.val] ↔
      (closedGraph fixedNumeralInterpretation FiniteSatisfaction.heightTerm).Evalb
        ![height.val.val,marker,cutoff.val.val] := by
  have graph := polynomial_graph_value model cs infinity FiniteSatisfaction.heightTerm marker height.val.val ![cutoff]
  have values : (fun i => (![cutoff] i).val.val) = ![cutoff.val.val] := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  rw [values] at graph
  exact (height_value model cutoff height).trans graph.symm

end Semantics

theorem proves_height : withInfinityCS ⊢ heightSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have result : ∀ marker cutoff height : V,
      FiniteSatisfaction.numberDef.Evalb ![cutoff] → FiniteSatisfaction.numberDef.Evalb ![height] →
      (FiniteSatisfaction.heightDef.Evalb ![height,cutoff] ↔
        (closedGraph fixedNumeralInterpretation FiniteSatisfaction.heightTerm).Evalb ![height,marker,cutoff]) := by
    intro marker cutoff height cutoffIn heightIn
    obtain ⟨cutoff,rfl⟩ := number_has_number model cs infinity cutoff cutoffIn
    obtain ⟨height,rfl⟩ := number_has_number model cs infinity height heightIn
    exact height_graph model cs infinity marker cutoff height
  simpa [heightSentence,models_iff,Matrix.comp_vecCons''] using result

theorem proves_predicateSplit : withInfinityCS ⊢ predicateSplitSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  simp [predicateSplitSentence,predicateDef,FiniteSatisfaction.numberDef,models_iff,
    Semiformula.Operator.val]

def sentences : List (Sentence language) := [heightSentence,predicateSplitSentence]

theorem sentence_proof {sentence : Sentence language} (member : sentence ∈ sentences) :
    withInfinityCS ⊢ sentence := by
  simp only [sentences,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact proves_height
  · exact proves_predicateSplit

end OpenTuring.Theory.NFU.Foundation.HeightBridge
