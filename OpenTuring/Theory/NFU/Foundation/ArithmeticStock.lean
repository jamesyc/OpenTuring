module
public import OpenTuring.Theory.NFU.Foundation.FixedArithmetic
public import OpenTuring.Theory.NFU.Foundation.PartitionProofs

/-! An explicit finite stock of actual source arithmetic proofs. The eight
calculation sentences are Robinson's elementary arithmetic laws. Four
function-graph sentences and the domain/equality sentences belong to the
same fixed-world arithmetic interpretation. No induction on the class
partition formula is included in this stock. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.ArithmeticStock
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

inductive Calculation where
  | succNeZero | succInjective | zeroOrSuccessor | addZero | addSuccessor
  | mulZero | mulSuccessor | lessThan
  deriving DecidableEq, Repr

def calculations : List Calculation :=
  [.succNeZero,.succInjective,.zeroOrSuccessor,.addZero,.addSuccessor,
    .mulZero,.mulSuccessor,.lessThan]

def calculation : Calculation → ArithmeticSentence
  | .succNeZero => “∀ a, a + 1 ≠ 0”
  | .succInjective => “∀ a b, a + 1 = b + 1 → a = b”
  | .zeroOrSuccessor => “∀ a, a = 0 ∨ ∃ b, a = b + 1”
  | .addZero => “∀ a, a + 0 = a”
  | .addSuccessor => “∀ a b, a + (b + 1) = (a + b) + 1”
  | .mulZero => “∀ a, a * 0 = 0”
  | .mulSuccessor => “∀ a b, a * (b + 1) = a * b + a”
  | .lessThan => “∀ a b, a < b ↔ ∃ c, a + (c + 1) = b”

theorem calculation_axiom (law : Calculation) : calculation law ∈ (𝗤 : ArithmeticTheory) := by
  cases law with
  | succNeZero => exact RobinsonQ.succNeZero
  | succInjective => exact RobinsonQ.succInj
  | zeroOrSuccessor => exact RobinsonQ.zeroOrSucc
  | addZero => exact RobinsonQ.addZero
  | addSuccessor => exact RobinsonQ.addSucc
  | mulZero => exact RobinsonQ.mulZero
  | mulSuccessor => exact RobinsonQ.mulSucc
  | lessThan => exact RobinsonQ.ltDef

theorem calculation_proof (law : Calculation) :
    withInfinityCS ⊢ fixedArithmetic.translate (calculation law) := by
  have weaker : 𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans
    (inferInstance : 𝗤 ⪯ 𝗣𝗔⁻) (inferInstance : 𝗣𝗔⁻ ⪯ 𝗣𝗔)
  exact proves_fixed_arithmetic (weaker.wk (Entailment.by_axm (calculation_axiom law)))

def domainSentence : Sentence language := “∃ x, %fixedArithmetic.domain x”

def equalitySentence : Sentence language :=
  “∀ x y, %fixedArithmetic.domain x → %fixedArithmetic.domain y →
    (%(fixedArithmetic.rel Language.Eq.eq) x y ↔ x = y)”

def functionSentence {k : Nat} (symbol : Language.ORing.Func k) : Sentence language :=
  ∀¹* “(⋀ i, %fixedArithmetic.domain #(i : Fin k)) →
    ∃! y, %fixedArithmetic.domain y ∧ %(fixedArithmetic.func symbol) y ⋯”

def graphSentences : List (Sentence language) :=
  [domainSentence,equalitySentence,functionSentence .zero,functionSentence .one,
    functionSentence .add,functionSentence .mul]

def sentences : List (Sentence language) :=
  calculations.map (fun law => fixedArithmetic.translate (calculation law)) ++ graphSentences

theorem length_sentences : sentences.length = 14 := rfl

theorem graph_proof {sentence : Sentence language} (member : sentence ∈ graphSentences) :
    withInfinityCS ⊢ sentence := by
  simp only [graphSentences,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedArithmetic.domain_nonempty
  · exact fixedArithmetic.preserve_eq
  · exact fixedArithmetic.func_defined .zero
  · exact fixedArithmetic.func_defined .one
  · exact fixedArithmetic.func_defined .add
  · exact fixedArithmetic.func_defined .mul

theorem sentence_proof {sentence : Sentence language} (member : sentence ∈ sentences) :
    withInfinityCS ⊢ sentence := by
  rcases List.mem_append.mp member with calculation | graph
  · obtain ⟨law,_,rfl⟩ := List.mem_map.mp calculation
    exact calculation_proof law
  · exact graph_proof graph

/-- The checked part of the local printer's source stock. The third
partition-to-satisfaction sentence is deliberately not asserted here. -/
def currentStock : List (Sentence language) :=
  PartitionSyntax.zeroSentence :: PartitionSyntax.successorSentence :: sentences

theorem currentStock_proof {sentence : Sentence language} (member : sentence ∈ currentStock) :
    withInfinityCS ⊢ sentence := by
  rcases List.mem_cons.mp member with rfl | member
  · exact PartitionSyntax.proves_zero
  · rcases List.mem_cons.mp member with rfl | member
    · exact PartitionSyntax.proves_successor
    · exact sentence_proof member

end OpenTuring.Theory.NFU.Foundation.ArithmeticStock
