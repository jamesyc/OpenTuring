module
public import OpenTuring.Theory.NFU.Foundation.NumeralAdditionFacts
public import OpenTuring.Arithmetic.Interpretation.NumeralMultiplication

/-! Three actual fixed source arithmetic lemmas for the guarded
multiplication printer. Their proofs use the existing fixed-domain omega
reading; no axiom about an ambient multiplication graph is added. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.PartitionNumerals
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open OpenTuring.OmegaInterpretation OpenTuring.Arithmetic.Interpretation
open scoped FFL.FirstOrder.Arithmetic

def mulZeroSentence : Sentence language :=
  “∀ e a b c, !predicateDef a → !fixedNumeralInterpretation.zero e b →
    !fixedNumeralInterpretation.zero e c → !fixedNumeralInterpretation.mul e a b c”

def mulOneSentence : Sentence language :=
  “∀ e a b c, !predicateDef a → !predicateDef c → !fixedNumeralInterpretation.one e b →
    !fixedNumeralInterpretation.eq e a c → !fixedNumeralInterpretation.mul e a b c”

def mulSuccessorSentence : Sentence language :=
  “∀ e a x y b c o, !predicateDef a → !predicateDef x →
    !fixedNumeralInterpretation.one e o → !fixedNumeralInterpretation.add e x o b →
    !fixedNumeralInterpretation.mul e a x y → !fixedNumeralInterpretation.add e y a c →
    !fixedNumeralInterpretation.mul e a b c”

section Semantics
variable {V : Type} [Nonempty V] [ambient : Tarski.Structure language V]
variable [Tarski.Structure.Eq language V]
variable (model : NFU.SetModel (setPredicate ambient) (membership ambient))
variable (cs : OpenTuring.SetTheory.Cantorian.Axiom (membership ambient))
variable (infinity : OpenTuring.SetTheory.Membership.AdjunctionInfinity (membership ambient))
variable [model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model model.FixedPoint
include model cs infinity

theorem mul_graph_value (marker output : V) (a b : N) :
    fixedNumeralInterpretation.mul.Evalb ![marker,a.val.val,b.val.val,output] ↔
      output = (a * b).val.val := by
  have result := (fixedArithmeticReading model cs infinity).guarded_function .mul ![a,b] output
  change _ ↔ output = (fixedArithmeticReading model cs infinity).embed (a * b) at result
  simpa [fixedNumeralInterpretation,ofDirect,Arithmetic.standardModel,
    fixedArithmeticReading_embed,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    model_mul_value] using result

end Semantics

theorem proves_mul_zero : withInfinityCS ⊢ mulZeroSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have result : ∀ marker a b c : V,
      predicateDef.Evalb ![a] → fixedNumeralInterpretation.zero.Evalb ![marker,b] →
      fixedNumeralInterpretation.zero.Evalb ![marker,c] →
      fixedNumeralInterpretation.mul.Evalb ![marker,a,b,c] := by
    intro marker a b c pa first second
    obtain ⟨a,rfl⟩ := predicate_has_number model cs infinity a pa
    obtain rfl := (zero_graph_value model cs infinity marker b).mp first
    obtain rfl := (zero_graph_value model cs infinity marker c).mp second
    exact (mul_graph_value model cs infinity marker _ a 0).mpr (by simp)
  simpa [mulZeroSentence,models_iff] using result

theorem proves_mul_one : withInfinityCS ⊢ mulOneSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have result : ∀ marker a b c : V,
      predicateDef.Evalb ![a] → predicateDef.Evalb ![c] →
      fixedNumeralInterpretation.one.Evalb ![marker,b] →
      fixedNumeralInterpretation.eq.Evalb ![marker,a,c] →
      fixedNumeralInterpretation.mul.Evalb ![marker,a,b,c] := by
    intro marker a b c pa pc one equal
    obtain ⟨a,rfl⟩ := predicate_has_number model cs infinity a pa
    obtain ⟨c,rfl⟩ := predicate_has_number model cs infinity c pc
    obtain rfl := (one_graph_value model cs infinity marker b).mp one
    obtain rfl := (equality_graph_value model cs infinity marker a c).mp equal
    exact (mul_graph_value model cs infinity marker _ a 1).mpr (by simp)
  simpa [mulOneSentence,models_iff] using result

theorem proves_mul_successor : withInfinityCS ⊢ mulSuccessorSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have result : ∀ marker a x y b c o : V,
      predicateDef.Evalb ![a] → predicateDef.Evalb ![x] →
      fixedNumeralInterpretation.one.Evalb ![marker,o] →
      fixedNumeralInterpretation.add.Evalb ![marker,x,o,b] →
      fixedNumeralInterpretation.mul.Evalb ![marker,a,x,y] →
      fixedNumeralInterpretation.add.Evalb ![marker,y,a,c] →
      fixedNumeralInterpretation.mul.Evalb ![marker,a,b,c] := by
    intro marker a x y b c o pa px one xb ay yc
    obtain ⟨a,rfl⟩ := predicate_has_number model cs infinity a pa
    obtain ⟨x,rfl⟩ := predicate_has_number model cs infinity x px
    obtain rfl := (one_graph_value model cs infinity marker o).mp one
    obtain rfl := (add_graph_value model cs infinity marker b x 1).mp xb
    obtain rfl := (mul_graph_value model cs infinity marker y a x).mp ay
    obtain rfl := (add_graph_value model cs infinity marker c (a*x) a).mp yc
    exact (mul_graph_value model cs infinity marker _ a (x+1)).mpr
      (congrArg (fun n => n.val.val) (by simp [_root_.mul_add] : a*x+a = a*(x+1)))
  simpa [mulSuccessorSentence,models_iff] using result

def multiplicationSentences : List (Sentence language) :=
  [mulZeroSentence,mulOneSentence,mulSuccessorSentence]

theorem multiplicationSentence_proof {sentence : Sentence language}
    (member : sentence ∈ multiplicationSentences) : withInfinityCS ⊢ sentence := by
  simp only [multiplicationSentences,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact proves_mul_zero
  · exact proves_mul_one
  · exact proves_mul_successor

theorem multiplicationFacts_of_stock {T : Theory language}
    (stock : ∀ sentence ∈ multiplicationSentences, T ⊢ sentence) :
    NumeralPrinter.MultiplicationFacts fixedNumeralInterpretation predicateDef T := by
  refine ⟨stock mulZeroSentence ?_,stock mulOneSentence ?_,stock mulSuccessorSentence ?_⟩
  all_goals simp [multiplicationSentences]

end OpenTuring.Theory.NFU.Foundation.PartitionNumerals
