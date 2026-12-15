module
public import OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.Semantics
public import OpenTuring.SetTheory.Omega.EndEmbeddingTerms

/-! Finite-satisfaction absoluteness under membership end embeddings.
The truth set and cutoff are mapped as actual sets. Every numeric assignment
is transported through the equivalence of the full internal omega domains;
no external standardness assumption is used. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation
open OpenTuring.SetTheory
open Numerical
open scoped FFL.FirstOrder.Arithmetic

variable {V W : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (embedding : MembershipEndEmbedding V W)
local notation "I" => arithmeticTranslation.Model V
local notation "A" => arithmeticTranslation.Model W

theorem atom_endEmbedding_iff {n k : Nat} (symbol : RelationSymbol k)
    (arguments : Fin k → Semiterm language Empty n) (truth : V) (numbers : Fin n → I) :
    (Semiformula.rel symbol arguments).Evalb (s := structureOf (signature (truthPredicate truth))) numbers ↔
      (Semiformula.rel symbol arguments).Evalb
        (s := structureOf (signature (truthPredicate (embedding.toEmbedding truth))))
        (fun i => embedding.numbers (numbers i)) := by
  have same := embedding.numbers_term_member_iff (atomTerm symbol arguments) numbers truth
  rw [atomTerm_value (truthPredicate truth),atomTerm_value (truthPredicate (embedding.toEmbedding truth))] at same
  cases symbol <;> exact same

theorem matrix_endEmbedding_iff {n : Nat} (formula : Semisentence language n)
    (quantifierFree : Numerical.quantifierFree formula = true) (truth : V) (numbers : Fin n → I) :
    formula.Evalb (s := structureOf (signature (truthPredicate truth))) numbers ↔
      formula.Evalb (s := structureOf (signature (truthPredicate (embedding.toEmbedding truth))))
        (fun i => embedding.numbers (numbers i)) := by
  induction formula using Semiformula.rec' with
  | hrel symbol arguments => exact atom_endEmbedding_iff embedding symbol arguments truth numbers
  | hnrel symbol arguments => exact not_congr (atom_endEmbedding_iff embedding symbol arguments truth numbers)
  | hverum => rfl
  | hfalsum => rfl
  | hand first second firstInduction secondInduction =>
    have valid : Numerical.quantifierFree first = true ∧ Numerical.quantifierFree second = true := by
      simpa only [Numerical.quantifierFree,Bool.and_eq_true] using quantifierFree
    exact and_congr (firstInduction valid.1 numbers) (secondInduction valid.2 numbers)
  | hor first second firstInduction secondInduction =>
    have valid : Numerical.quantifierFree first = true ∧ Numerical.quantifierFree second = true := by
      simpa only [Numerical.quantifierFree,Bool.and_eq_true] using quantifierFree
    exact or_congr (firstInduction valid.1 numbers) (secondInduction valid.2 numbers)
  | hall formula induction => cases quantifierFree
  | hexs formula induction => cases quantifierFree

theorem clause_endEmbedding_iff (clause : Clause) (truth cutoff : V) :
    ClauseSatisfied clause truth cutoff ↔
      ClauseSatisfied clause (embedding.toEmbedding truth) (embedding.toEmbedding cutoff) := by
  constructor
  · intro satisfied numbers bounded
    let pulled : Fin 4 → I := fun i => embedding.numbers.symm (numbers i)
    have images : (fun i => embedding.numbers (pulled i)) = numbers :=
      funext fun i => embedding.numbers.apply_symm_apply (numbers i)
    have below : ∀ atom ∈ support clause, (atom.val pulled Empty.elim).val ∈ cutoff := by
      intro atom member
      apply (embedding.numbers_term_member_iff atom pulled cutoff).mpr
      rw [images]
      exact bounded atom member
    have result := (matrix_endEmbedding_iff embedding (Syntax.body clause) (clause_quantifierFree clause) truth pulled).mp
      (satisfied pulled below)
    simpa only [images] using result
  · intro satisfied numbers bounded
    apply (matrix_endEmbedding_iff embedding (Syntax.body clause) (clause_quantifierFree clause) truth numbers).mpr
    apply satisfied (fun i => embedding.numbers (numbers i))
    intro atom member
    exact (embedding.numbers_term_member_iff atom numbers cutoff).mp (bounded atom member)

theorem satisfied_endEmbedding_iff (truth cutoff : V) :
    Satisfied truth cutoff ↔ Satisfied (embedding.toEmbedding truth) (embedding.toEmbedding cutoff) :=
  forall_congr' fun clause => clause_endEmbedding_iff embedding clause truth cutoff

theorem satDef_endEmbedding_iff (truth cutoff : V) :
    satDef.Evalb ![truth,cutoff] ↔ satDef.Evalb ![embedding.toEmbedding truth,embedding.toEmbedding cutoff] := by
  rw [sat_value,sat_value]
  exact satisfied_endEmbedding_iff embedding truth cutoff

end OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction
