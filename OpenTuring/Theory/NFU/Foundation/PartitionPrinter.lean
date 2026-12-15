module
public import OpenTuring.Theory.NFU.Foundation.PartitionNumeralFacts
public import OpenTuring.Theory.NFU.Foundation.Relational
public import OpenTuring.FirstOrder.FiniteTheoryCoding

/-! A finite source stock and its actual internal partition printer.
Each stock sentence has an ordinary NFU + Infinity + CS proof. The finite
theory has the literal-list Delta-one recognizer. The printer theorem holds
for all indices of every arithmetic model, including nonstandard indices. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.PartitionNumerals
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open OpenTuring.OmegaInterpretation OpenTuring.Arithmetic.Interpretation
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def zeroExistsSentence : Sentence language :=
  “∀ e, ∃ y, !fixedNumeralInterpretation.zero e y”

def oneExistsSentence : Sentence language :=
  “∀ e, ∃ y, !fixedNumeralInterpretation.one e y”

def successorExistsSentence : Sentence language :=
  “∀ e a b, !predicateDef a → !fixedNumeralInterpretation.one e b →
    ∃ y, !fixedNumeralInterpretation.add e a b y”

theorem proves_zero_exists : withInfinityCS ⊢ zeroExistsSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have result : ∀ marker : V, ∃ output : V,
      fixedNumeralInterpretation.zero.Evalb ![marker,output] := by
    intro marker
    exact ⟨(0 : arithmeticTranslation.Model model.FixedPoint).val.val,
      (zero_graph_value model cs infinity marker _).mpr rfl⟩
  simpa [zeroExistsSentence,models_iff] using result

theorem proves_one_exists : withInfinityCS ⊢ oneExistsSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have result : ∀ marker : V, ∃ output : V,
      fixedNumeralInterpretation.one.Evalb ![marker,output] := by
    intro marker
    exact ⟨(1 : arithmeticTranslation.Model model.FixedPoint).val.val,
      (one_graph_value model cs infinity marker _).mpr rfl⟩
  simpa [oneExistsSentence,models_iff] using result

theorem proves_successor_exists : withInfinityCS ⊢ successorExistsSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have result : ∀ marker a b : V,
      predicateDef.Evalb ![a] → fixedNumeralInterpretation.one.Evalb ![marker,b] →
      ∃ output : V, fixedNumeralInterpretation.add.Evalb ![marker,a,b,output] := by
    intro marker a b previous one
    have domain : fixedArithmetic.domain.val ![a] :=
      (show fixedArithmetic.domain.val ![a] ∧
        PartitionSyntax.partitionDef.Evalb ![a] from by simpa [predicateDef] using previous).1
    obtain ⟨n,same⟩ := ((fixedArithmeticReading model cs infinity).domain a).mp domain
    change n.val.val = a at same
    subst a
    obtain rfl := (one_graph_value model cs infinity marker b).mp one
    exact ⟨(n + 1).val.val,(add_graph_value model cs infinity marker _ n 1).mpr rfl⟩
  simpa [successorExistsSentence,models_iff] using result

def printerSentences : List (Sentence language) :=
  [zeroSentence,oneSentence,successorSentence,
    zeroExistsSentence,oneExistsSentence,successorExistsSentence]

theorem length_printerSentences : printerSentences.length = 6 := rfl

theorem printerSentence_proof {sentence : Sentence language}
    (member : sentence ∈ printerSentences) : withInfinityCS ⊢ sentence := by
  simp only [printerSentences,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact proves_zero
  · exact proves_one
  · exact proves_successor
  · exact proves_zero_exists
  · exact proves_one_exists
  · exact proves_successor_exists

def printerTheory : Theory language := {sentence | sentence ∈ printerSentences}

instance : Theory.Δ₁ printerTheory := Theory.Δ₁.ofList printerSentences

theorem predicateFacts_of_stock {T : Theory language}
    (stock : ∀ sentence ∈ printerSentences, T ⊢ sentence) :
    NumeralPrinter.PredicateFacts fixedNumeralInterpretation predicateDef T := by
  refine ⟨stock zeroSentence ?_,stock oneSentence ?_,stock successorSentence ?_⟩
  all_goals simp [printerSentences]

theorem existenceFacts_of_stock {T : Theory language}
    (stock : ∀ sentence ∈ printerSentences, T ⊢ sentence) :
    NumeralPrinter.ExistenceFacts fixedNumeralInterpretation predicateDef T := by
  refine ⟨stock zeroExistsSentence ?_,stock oneExistsSentence ?_,
    stock successorExistsSentence ?_⟩
  all_goals simp [printerSentences]

theorem printer_predicateFacts : NumeralPrinter.PredicateFacts fixedNumeralInterpretation
    predicateDef printerTheory := by
  constructor
  all_goals apply Entailment.by_axm
  all_goals simp [printerTheory,printerSentences,zeroSentence,oneSentence,successorSentence]

theorem printer_existenceFacts : NumeralPrinter.ExistenceFacts fixedNumeralInterpretation
    predicateDef printerTheory := by
  constructor
  all_goals apply Entailment.by_axm
  all_goals simp [printerTheory,printerSentences,zeroExistsSentence,oneExistsSentence,
    successorExistsSentence]

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The actual finite source stock proves the partition assertion at every
internally coded numeral, with its fixed arithmetic-domain guard. -/
theorem internal_partition (marker : Bootstrapping.Term M language) (n : M) :
    printerTheory.internalize M ⊢
      NumeralPrinter.predicateFormula fixedNumeralInterpretation predicateDef marker n :=
  NumeralPrinter.predicate printer_predicateFacts marker n

/-- The same finite stock proves existence of the numeral value used by
the partition assertion and the local truth-set reading. -/
theorem internal_numeral_exists (marker : Bootstrapping.Term M language) (n : M) :
    printerTheory.internalize M ⊢
      ∃¹ NumeralPrinter.valueFormula fixedNumeralInterpretation marker n :=
  NumeralPrinter.exists_value printer_predicateFacts printer_existenceFacts marker n

theorem internal_partition_code (marker : Bootstrapping.Term M language) (n : M) :
    Bootstrapping.Provable printerTheory
      (NumeralPrinter.predicateCode fixedNumeralInterpretation predicateDef marker.val n) := by
  simpa [NumeralPrinter.predicateFormula_val] using
    tprovable_iff_provable.mp (internal_partition marker n)

theorem internal_partition_of_stock {T : Theory language} [T.Δ₁]
    (stock : ∀ sentence ∈ printerSentences, T ⊢ sentence)
    (marker : Bootstrapping.Term M language) (n : M) :
    T.internalize M ⊢
      NumeralPrinter.predicateFormula fixedNumeralInterpretation predicateDef marker n :=
  NumeralPrinter.predicate (predicateFacts_of_stock stock) marker n

theorem internal_numeral_exists_of_stock {T : Theory language} [T.Δ₁]
    (stock : ∀ sentence ∈ printerSentences, T ⊢ sentence)
    (marker : Bootstrapping.Term M language) (n : M) :
    T.internalize M ⊢ ∃¹ NumeralPrinter.valueFormula fixedNumeralInterpretation marker n :=
  NumeralPrinter.exists_value (predicateFacts_of_stock stock) (existenceFacts_of_stock stock)
    marker n

end OpenTuring.Theory.NFU.Foundation.PartitionNumerals
