module
public import OpenTuring.Theory.NFU.Foundation.NumeralAdditionFacts
public import OpenTuring.Arithmetic.Interpretation.NumeralOrder

/-! The fixed positive-order arithmetic sentence used by the closed
numeral proof printer, proved in the actual fixed-domain omega model. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.PartitionNumerals
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open OpenTuring.OmegaInterpretation OpenTuring.Arithmetic.Interpretation
open scoped FFL.FirstOrder.Arithmetic

def positiveOrderSentence : Sentence language :=
  “∀ e a d o y z, !predicateDef a → !predicateDef d →
    !fixedNumeralInterpretation.one e o → !fixedNumeralInterpretation.add e d a y →
    !fixedNumeralInterpretation.add e y o z → !fixedNumeralInterpretation.lt e a z”

section Semantics
variable {V : Type} [Nonempty V] [ambient : Tarski.Structure language V]
variable [Tarski.Structure.Eq language V]
variable (model : NFU.SetModel (setPredicate ambient) (membership ambient))
variable (cs : OpenTuring.SetTheory.Cantorian.Axiom (membership ambient))
variable (infinity : OpenTuring.SetTheory.Membership.AdjunctionInfinity (membership ambient))
variable [model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model model.FixedPoint
include model cs infinity

theorem lt_graph_value (marker : V) (a b : N) :
    fixedNumeralInterpretation.lt.Evalb ![marker,a.val.val,b.val.val] ↔ a < b := by
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  exact ofDirect_lessThan_points (fixedArithmeticReading model cs infinity) marker a b

end Semantics

theorem proves_positive_order : withInfinityCS ⊢ positiveOrderSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have result : ∀ marker a d o y z : V,
      predicateDef.Evalb ![a] → predicateDef.Evalb ![d] →
      fixedNumeralInterpretation.one.Evalb ![marker,o] →
      fixedNumeralInterpretation.add.Evalb ![marker,d,a,y] →
      fixedNumeralInterpretation.add.Evalb ![marker,y,o,z] →
      fixedNumeralInterpretation.lt.Evalb ![marker,a,z] := by
    intro marker a d o y z pa pd one dy yz
    obtain ⟨a,rfl⟩ := predicate_has_number model cs infinity a pa
    obtain ⟨d,rfl⟩ := predicate_has_number model cs infinity d pd
    obtain rfl := (one_graph_value model cs infinity marker o).mp one
    obtain rfl := (add_graph_value model cs infinity marker y d a).mp dy
    obtain rfl := (add_graph_value model cs infinity marker z (d+a) 1).mp yz
    exact (lt_graph_value model cs infinity marker a (d+a+1)).mpr
      (lt_succ_iff_le.mpr le_add_self)
  simpa [positiveOrderSentence,models_iff] using result

def orderSentences : List (Sentence language) := [positiveOrderSentence]

theorem orderSentence_proof {sentence : Sentence language}
    (member : sentence ∈ orderSentences) : withInfinityCS ⊢ sentence := by
  obtain rfl := List.mem_singleton.mp member
  exact proves_positive_order

theorem orderFacts_of_stock {T : Theory language}
    (stock : ∀ sentence ∈ orderSentences, T ⊢ sentence) :
    NumeralPrinter.OrderFacts fixedNumeralInterpretation predicateDef T :=
  ⟨stock positiveOrderSentence (by simp [orderSentences])⟩

end OpenTuring.Theory.NFU.Foundation.PartitionNumerals
