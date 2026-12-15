module
public import OpenTuring.Theory.NFU.Foundation.FiniteMatrixReading
public import OpenTuring.Theory.NFU.Foundation.PolynomialBounds

/-! One literal finite source stock for all forty numerical matrix
readings. Every member is an already proved NFU+Infinity+CS theorem. The
list contains no bank-existence sentence or satisfaction assumption. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.FiniteReadingStock
open FFL FFL.FirstOrder
open PartitionNumerals

def polynomials : List (ArithmeticSemiterm Empty 4) :=
  NF.FiniteAxioms.clauses.flatMap NF.FiniteAxioms.Numerical.support

def sentences : List (Sentence language) :=
  calculationSentences ++ [lessThanMembershipSentence] ++
    polynomials.map polynomialCoherenceSentence ++ FiniteClauseFacts.sentences

theorem sentence_proof {sentence : Sentence language} (member : sentence ∈ sentences) :
    withInfinityCS ⊢ sentence := by
  simp only [sentences,List.mem_append] at member
  rcases member with ((member | member) | member) | member
  · exact calculationSentence_proof member
  · obtain rfl := List.mem_singleton.mp member
    exact proves_lessThan_membership
  · obtain ⟨term,_,rfl⟩ := List.mem_map.mp member
    exact proves_polynomial_coherence term
  · exact FiniteClauseFacts.sentence_proof member

def theory : Theory language := {sentence | sentence ∈ sentences}

instance : Theory.Δ₁ theory := Theory.Δ₁.ofList sentences

theorem theory_proves (sentence : Sentence language) (member : sentence ∈ sentences) : theory ⊢ sentence :=
  Entailment.by_axm member

section Stock
variable {T : Theory language} (stock : ∀ sentence ∈ sentences, T ⊢ sentence)
include stock

theorem calculation_stock (sentence : Sentence language) (member : sentence ∈ calculationSentences) : T ⊢ sentence :=
  stock sentence (by simp only [sentences,List.mem_append]; exact Or.inl (Or.inl (Or.inl member)))

theorem order_membership : T ⊢ lessThanMembershipSentence :=
  stock lessThanMembershipSentence (by simp [sentences])

theorem coherence (clause : NF.FiniteAxioms.Clause) (term : ArithmeticSemiterm Empty 4)
    (member : term ∈ NF.FiniteAxioms.Numerical.support clause) : T ⊢ polynomialCoherenceSentence term := by
  apply stock
  simp only [sentences,List.mem_append]
  apply Or.inl
  apply Or.inr
  apply List.mem_map.mpr
  exact ⟨term,List.mem_flatMap.mpr ⟨clause,NF.FiniteAxioms.clauses_complete clause,member⟩,rfl⟩

theorem clause (clause : NF.FiniteAxioms.Clause) : T ⊢ FiniteClauseFacts.clauseSentence clause := by
  apply stock
  simp only [sentences,List.mem_append]
  apply Or.inr
  exact List.mem_map.mpr ⟨clause,NF.FiniteAxioms.clauses_complete clause,rfl⟩

end Stock

end OpenTuring.Theory.NFU.Foundation.FiniteReadingStock
