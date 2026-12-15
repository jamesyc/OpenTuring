module
public import NFCS149.Interpretation.SplitModel
public import OpenTuring.Theory.NFU.ApplicativeComprehension

/-! The actual external core-NFU interpretation of a consistent generated
numerical algebra. This combines the constructed splitting quotient with the
proved finite characteristic-expression compiler. Infinity, full CS, finite
proof transport, and PA internalization are deliberately separate conclusions.
-/
@[expose] public section

namespace NFCS149.Interpretation
open OpenTuring.Calculus.Applicative
open OpenTuring.Calculus.Applicative.Splitting
open OpenTuring.Calculus.Applicative.Stratified
open OpenTuring.SetTheory.Applicative.BooleanMembership
open NFCS149.Calculus

/-- A non-collapsed generated algebra supplies an actual core NFU model,
including stratified comprehension with the explicit set predicate. -/
theorem nfu_model_of_not_generated (no_contradiction : ¬Generated 2) :
    ∃ (A : Type) (S : A → Prop) (E : A → A → Prop),
      Nonempty A ∧ OpenTuring.Theory.NFU.SetModel S E := by
  obtain ⟨A,s,laws,total,different,_⟩ :=
    NumericalAlgebra.split_quotient_exists no_contradiction
  obtain ⟨tester⟩ := BooleanTester.exists_of_split laws total
    (eye s) (K s (eye s)) different
  let ctx := BooleanContext.ofTester tester laws
  exact ⟨A,IsSet ctx,Membership ctx,⟨tester.truth⟩,
    OpenTuring.Theory.NFU.applicative_model ctx⟩

end NFCS149.Interpretation
