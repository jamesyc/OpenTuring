module
public import OpenTuring.Theory.NFU.Foundation.NumeralMultiplicationFacts
public import OpenTuring.Theory.NFU.Foundation.NumeralOrderFacts

/-! A finite stock of actual source theorems for guarded numeral
calculations. The stock is independently decidable and contains no finite
satisfaction or tower-existence assumption. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.PartitionNumerals
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open OpenTuring.Arithmetic.Interpretation
open scoped FFL.FirstOrder.Arithmetic

def calculationSentences : List (Sentence language) :=
  printerSentences ++ functionSentences ++ additionSentences ++
    multiplicationSentences ++ orderSentences

theorem calculationSentence_proof {sentence : Sentence language}
    (member : sentence ∈ calculationSentences) : withInfinityCS ⊢ sentence := by
  simp only [calculationSentences,List.mem_append] at member
  rcases member with (((member | member) | member) | member) | member
  · exact printerSentence_proof member
  · exact functionSentence_proof member
  · exact additionSentence_proof member
  · exact multiplicationSentence_proof member
  · exact orderSentence_proof member

def calculationTheory : Theory language := {sentence | sentence ∈ calculationSentences}

instance : Theory.Δ₁ calculationTheory :=
  Theory.Δ₁.ofList calculationSentences

section Stock
variable {T : Theory language}
variable (stock : ∀ sentence ∈ calculationSentences, T ⊢ sentence)
include stock

theorem calculation_predicateFacts :
    NumeralPrinter.PredicateFacts fixedNumeralInterpretation predicateDef T :=
  predicateFacts_of_stock (fun sentence member => stock sentence (by
    simp only [calculationSentences,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl member)))))

theorem calculation_existenceFacts :
    NumeralPrinter.ExistenceFacts fixedNumeralInterpretation predicateDef T :=
  existenceFacts_of_stock (fun sentence member => stock sentence (by
    simp only [calculationSentences,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl member)))))

theorem calculation_functionFacts :
    NumeralPrinter.FunctionFacts fixedNumeralInterpretation predicateDef T :=
  functionFacts_of_stock (fun sentence member => stock sentence (by
    simp only [calculationSentences,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr member)))))

theorem calculation_additionFacts :
    NumeralPrinter.AdditionFacts fixedNumeralInterpretation predicateDef T :=
  additionFacts_of_stock (fun sentence member => stock sentence (by
    simp only [calculationSentences,List.mem_append]
    exact Or.inl (Or.inl (Or.inr member))))

theorem calculation_multiplicationFacts :
    NumeralPrinter.MultiplicationFacts fixedNumeralInterpretation predicateDef T :=
  multiplicationFacts_of_stock (fun sentence member => stock sentence (by
    simp only [calculationSentences,List.mem_append]
    exact Or.inl (Or.inr member)))

theorem calculation_orderFacts :
    NumeralPrinter.OrderFacts fixedNumeralInterpretation predicateDef T :=
  orderFacts_of_stock (fun sentence member => stock sentence (by
    simp only [calculationSentences,List.mem_append]
    exact Or.inr member))

variable [T.Δ₁] {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem numeral_predicate (marker : Bootstrapping.Term M language) (n : M) :
    T.internalize M ⊢ NumeralPrinter.predicateFormula fixedNumeralInterpretation
      predicateDef marker n :=
  NumeralPrinter.predicate (calculation_predicateFacts stock) marker n

theorem numeral_exists (marker : Bootstrapping.Term M language) (n : M) :
    T.internalize M ⊢ ∃¹ NumeralPrinter.valueFormula fixedNumeralInterpretation marker n :=
  NumeralPrinter.exists_value (calculation_predicateFacts stock)
    (calculation_existenceFacts stock) marker n

theorem numeral_functional (marker : Bootstrapping.Term M language) (n : M) :
    T.internalize M ⊢ funF fixedNumeralInterpretation marker (𝕹 n) :=
  NumeralPrinter.functional (calculation_predicateFacts stock)
    (calculation_functionFacts stock) marker n

theorem numeral_addition (marker : Bootstrapping.Term M language) (n m : M) :
    T.internalize M ⊢ NumeralPrinter.additionFormula fixedNumeralInterpretation marker n m :=
  NumeralPrinter.addition (calculation_predicateFacts stock)
    (calculation_functionFacts stock) (calculation_additionFacts stock) marker n m

theorem numeral_multiplication (marker : Bootstrapping.Term M language) (n m : M) :
    T.internalize M ⊢ NumeralPrinter.multiplicationFormula fixedNumeralInterpretation marker n m :=
  NumeralPrinter.multiplication (calculation_predicateFacts stock)
    (calculation_existenceFacts stock) (calculation_functionFacts stock)
    (calculation_additionFacts stock) (calculation_multiplicationFacts stock) marker n m

theorem numeral_lessThan (marker : Bootstrapping.Term M language) {n m : M} (less : n < m) :
    T.internalize M ⊢ NumeralPrinter.lessThanFormula fixedNumeralInterpretation marker n m :=
  NumeralPrinter.lessThan (calculation_predicateFacts stock)
    (calculation_existenceFacts stock) (calculation_functionFacts stock)
    (calculation_additionFacts stock) (calculation_orderFacts stock) marker less

end Stock

theorem calculationTheory_proves (sentence : Sentence language)
    (member : sentence ∈ calculationSentences) : calculationTheory ⊢ sentence :=
  Entailment.by_axm member

end OpenTuring.Theory.NFU.Foundation.PartitionNumerals
