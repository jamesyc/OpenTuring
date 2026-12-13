module
public import OpenTuring.Arithmetic.InternalTrace
public import Foundation.FirstOrder.Arithmetic.R0.Basic

@[expose] public section

/-! Internal proof-book induction and transfer for arithmetized provability. -/
namespace OpenTuring.Calculus.ArithmeticProofBooks

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- A book supplies a sequence of lines, each checked against its earlier
lines. The choice of calculus is expressed by the line relation. -/
def Proves (line : M → M → Prop) (goal : M) : Prop :=
  ∃ book : M, (∀ i < len book, line book i) ∧ ∃ i < len book, book.[i] = goal

/-- Induction along a model-length proof book. The caller supplies the
definable lookup in one fixed book and checks each line against its predecessors. -/
theorem line_induction {value : M → M} {result : M → Prop} {length : M}
    (lookup : 𝚺ᴬ₁-Function₁ value) (defined : 𝚺ᴬ_[3]-Predicate result)
    (step : ∀ i < length, (∀ j < i, result (value j)) → result (value i)) :
    ∀ i < length, result (value i) := by
  let P := fun n : M => ∀ i < n, i < length → result (value i)
  let : 𝚺ᴬ_[3]-Function₁ value := lookup.of_lt (by decide)
  have P_def : 𝚺ᴬ_[3]-Predicate P := by
    unfold P
    definability
  have prefixes := InductionOnHierarchy.succ_induction 𝚺 3 P_def
    (by intro i hi; exact (not_lt_zero hi).elim) (by
      intro n prev i hi inBook
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with earlier | rfl
      · exact prev i earlier inBook
      · exact step i inBook (fun j hj => prev j hj (hj.trans inBook)))
  exact fun i hi => prefixes (i+1) i (lt_add_one _) hi

/-- Every line of a valid vector book satisfies a definable predicate if
it is preserved by the line checker. -/
theorem of_proves {line : M → M → Prop} {result : M → Prop}
    (defined : 𝚺ᴬ_[3]-Predicate result)
    (step : ∀ book i, line book i → (∀ j < i, result book.[j]) → result book.[i])
    {goal : M} (proof : Proves line goal) : result goal := by
  obtain ⟨book,checked,index,inside,rfl⟩ := proof
  exact line_induction (value := fun i => book.[i]) (by definability) defined
    (fun i hi => step book i (checked i hi)) index inside

/-- A standard witness for a Σ₁ proof predicate supplies the same assertion
about the numeral in every model of PA. -/
theorem lift_standard (formula : 𝚺ᴬ₁.Semisentence 1) {goal : Nat}
    (proof : formula.val.Evalb ![goal]) : formula.val.Evalb ![(goal : M)] := by
  have lifted := bold_sigma_one_completeness' (M := M) formula.sigma_prop proof
  simpa only [numeral_eq_natCast, Function.comp_def, Matrix.comp_vecCons',
    Matrix.vec_single_eq_const] using lifted

/-- The closed instance of a unary proof predicate for a fixed goal numeral. -/
def atNumeral (formula : 𝚺ᴬ₁.Semisentence 1) (goal : Nat) : 𝚺ᴬ₁.Sentence :=
  .mkSigma “!formula !(↑goal : ArithmeticSemiterm Empty 0)”

theorem atNumeral_eval (formula : 𝚺ᴬ₁.Semisentence 1) (goal : Nat) :
    (atNumeral formula goal).val.Evalb (![] : Fin 0 → M) ↔ formula.val.Evalb ![(goal : M)] := by
  have value : Semiterm.val (![] : Fin 0 → M) Empty.elim
      (↑goal : ArithmeticSemiterm Empty 0) = (goal : M) := by
    simp [numeral_eq_natCast]
  have rewritten : Semiterm.val (![] : Fin 0 → M) Empty.elim
      (Rew.subst ![] (↑goal : ArithmeticSemiterm Empty 0)) = (goal : M) := by
    rw [Semiterm.val_substs]
    rw [Matrix.empty_eq (Semiterm.val (![] : Fin 0 → M) Empty.elim ∘ ![])]
    exact value
  simp only [atNumeral, Bounding.HierarchySymbol.Semiformula.val_mkSigma,
    Semiformula.eval_substs, Function.comp_def, Matrix.vec_single_eq_const, rewritten]

/-- Modelwise transport of refutations yields a proof of equivalence in PA. -/
theorem pa_iff (left right : 𝚺ᴬ₁.Semisentence 1) (goal : Nat)
    (equiv : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      left.val.Evalb ![(goal : M)] ↔ right.val.Evalb ![(goal : M)]) :
    𝗣𝗔 ⊢ (atNumeral left goal).val 🡘 (atNumeral right goal).val := by
  apply Arithmetic.complete.{0} 𝗣𝗔 _
  intro M _ _
  simpa only [models_iff, Semiformula.Realize, LogicalConnective.HomClass.map_iff,
    LogicalConnective.Prop.iff_eq, ←Semiformula.Evalb.eq_1, atNumeral_eval] using equiv M

end OpenTuring.Calculus.ArithmeticProofBooks
