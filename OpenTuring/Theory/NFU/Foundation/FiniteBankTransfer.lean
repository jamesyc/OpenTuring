module
public import OpenTuring.Theory.NFU.Foundation.BankPrinter
public import OpenTuring.Theory.NFU.Foundation.RefutationWitness
public import OpenTuring.Theory.NFU.Foundation.ApplicativeTransfer

/-! A literal finite source stock for the bounded-witness argument.
The source-refutation theorem is unconditional for this explicitly listed
theory. Transferring it to the applicative calculus additionally requires an
ordinary proof of the actual bank sentence. The separate FiniteBank module
constructs that proof; it is not an axiom or field hidden in this construction. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.FiniteBankTransfer
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open OpenTuring.Arithmetic.Interpretation
open NumeralPrinter NumeralPrinter.Polynomial PartitionNumerals
open OpenTuring.FirstOrder.InternalQuantifiers
open _root_.FFL.FirstOrder.Entailment
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open scoped OpenTuring.Arithmetic.Interpretation.ProofTactics

def sentences : List (Sentence language) :=
  FiniteReadingStock.sentences ++ HeightBridge.sentences ++ [FiniteSatisfaction.bankSentence]

def theory : Theory language := {sentence | sentence ∈ sentences}

instance : Theory.Δ₁ theory := Theory.Δ₁.ofList sentences

theorem reading_stock (sentence : Sentence language) (member : sentence ∈ FiniteReadingStock.sentences) :
    theory ⊢ sentence := by
  apply Entailment.by_axm
  change sentence ∈ sentences
  exact List.mem_append_left _ (List.mem_append_left _ member)

theorem height_stock (sentence : Sentence language) (member : sentence ∈ HeightBridge.sentences) :
    theory ⊢ sentence := by
  apply Entailment.by_axm
  change sentence ∈ sentences
  exact List.mem_append_left _ (List.mem_append_right _ member)

theorem bank_axiom : theory ⊢ FiniteSatisfaction.bankSentence := by
  apply Entailment.by_axm
  change FiniteSatisfaction.bankSentence ∈ sentences
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

theorem source_proof (bank : withInfinityCS ⊢ FiniteSatisfaction.bankSentence)
    (sentence : Sentence language) (member : sentence ∈ sentences) : withInfinityCS ⊢ sentence := by
  simp only [sentences,List.mem_append] at member
  rcases member with (reading | height) | bankMember
  · exact FiniteReadingStock.sentence_proof reading
  · exact HeightBridge.sentence_proof height
  · obtain rfl := List.mem_singleton.mp bankMember
    exact bank

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := language)

theorem prop_refute {U : InternalTheory V language} {A B : Bootstrapping.Formula V language}
    (negative : U ⊢ A 🡒 B 🡒 ⊥) (positive : U ⊢ A 🡒 B) : U ⊢ A 🡒 ⊥ := by
  cl_prover [negative,positive]

theorem internal_refutation (refutation : Provable NF.FiniteAxioms.theory (^⊥ : V)) :
    Provable theory (^⊥ : V) := by
  obtain ⟨bound,excluded⟩ := RefutationReading.refutation_excludes_exists reading_stock refutation
  have witness := BankPrinter.exists_satisfaction reading_stock height_stock bank_axiom bound (&'1) (&'0)
  have contradiction : theory.internalize V ⊢
      numeralAt fixedNumeralInterpretation (&'1) bound (&'0) 🡒 ⊥ := prop_refute excluded witness
  have eliminated : theory.internalize V ⊢ ∃¹ valueFormula fixedNumeralInterpretation (&'0) bound 🡒 ⊥ := by
    unfold valueFormula
    apply exs_imp!
    nrm
    exact contradiction
  exact toProvable (eliminated ⨀ numeral_exists (FiniteReadingStock.calculation_stock reading_stock) (&'0) bound)

theorem applicative_refutation (bank : withInfinityCS ⊢ FiniteSatisfaction.bankSentence)
    (refutation : Provable NF.FiniteAxioms.theory (^⊥ : V)) :
    Provable Calculus.Applicative.FirstOrder.readbackTheory (^⊥ : V) :=
  Applicative.finite_refutation sentences (source_proof bank) (internal_refutation refutation)

end OpenTuring.Theory.NFU.Foundation.FiniteBankTransfer
