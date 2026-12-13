module
public import OpenTuring.SetTheory.Coding.FoundationFormulaEncoding
public import OpenTuring.FirstOrder.MembershipFragment

/-! Encode the finite membership fragment through the shared Foundation encoder. -/
@[expose] public section
namespace OpenTuring.SetTheory.Coding.FormulaWords
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem encode_finite_formula {n : Nat} (formula : OpenTuring.FirstOrder.MembershipFragment.Formula n)
    (before : V) (old : IsFormulaWord before) :
    ∃ word index, EncodedPredicate (fun d v => formula.eval (fun x y => x.val ∈ y.val) v) before word index := by
  obtain ⟨word, index, code⟩ :=
    encode_foundation_formula (OpenTuring.FirstOrder.MembershipFragment.toFormula formula) before old
  exact ⟨word, index, code.formed, code.earlierWord, code.indexMem, code.arity,
    fun assignment => (code.evaluates assignment).trans
      (OpenTuring.FirstOrder.MembershipFragment.toFormula_eval formula _)⟩

end OpenTuring.SetTheory.Coding.FormulaWords
