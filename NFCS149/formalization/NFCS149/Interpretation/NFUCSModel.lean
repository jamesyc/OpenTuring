module
public import NFCS149.Interpretation.QuotientReadback
public import OpenTuring.Theory.NFU.ApplicativeCantorian
public import OpenTuring.Theory.NFU.Infinity

/-! The actual external NFU+CS interpretation of the non-collapsed numerical
algebra. The seventh row supplies the local readback witness, and the generic
Boolean interpretation constructs every canonical singleton graph and proves
internal adjunction Infinity. The PA-internal NF+CS refutation transformation
is a separate proof obligation.
-/
@[expose] public section

namespace NFCS149.Interpretation
open OpenTuring.Calculus.Applicative
open OpenTuring.Calculus.Applicative.Splitting
open OpenTuring.Calculus.Applicative.Stratified
open OpenTuring.SetTheory.Applicative.BooleanMembership
open NFCS149.Calculus

/-- The calibrated Boolean model is built from the concrete split quotient;
its truth object has identity action and it retains the literal READ law. -/
theorem readback_boolean_model_of_not_generated (no_contradiction : ¬Generated 2) :
    ∃ (A : Type) (s : Signature A) (ctx : BooleanContext s) (base : A),
      Total s ∧ (∀x, s.app ctx.tester.truth x = x) ∧
      (∀x, s.app base (header s x) = K s x) ∧ Readback.Local s base := by
  obtain ⟨A,s,base,laws,total,different,retrieve,localRead⟩ :=
    NumericalAlgebra.readback_quotient_exists no_contradiction
  obtain ⟨tester,truthIdentity⟩ := BooleanTester.exists_of_split_with_identity laws total
    (eye s) (K s (eye s)) different
  exact ⟨A,s,BooleanContext.ofTester tester laws,base,total,truthIdentity,retrieve,localRead⟩

/-- A non-collapsed generated algebra supplies an actual NFU model satisfying
full CS, with no well-orderability restriction on the Cantorian domain. -/
theorem nfu_cs_model_of_not_generated (no_contradiction : ¬Generated 2) :
    ∃ (A : Type) (S : A → Prop) (E : A → A → Prop),
      Nonempty A ∧ OpenTuring.Theory.NFU.SetModel S E ∧
      OpenTuring.SetTheory.Cantorian.Axiom E := by
  obtain ⟨A,s,ctx,base,total,truthIdentity,retrieve,localRead⟩ :=
    readback_boolean_model_of_not_generated no_contradiction
  exact ⟨A,IsSet ctx,Membership ctx,⟨ctx.tester.truth⟩,
    OpenTuring.Theory.NFU.applicative_model ctx,
    OpenTuring.Theory.NFU.applicative_cantorian ctx total truthIdentity base retrieve localRead⟩

/-- The reverse algebra interpretation includes the actual internal
adjunction-family Infinity statement, in addition to all NFU axioms and
full CS. This is a semantic construction, not a proof-code translation. -/
theorem nfu_infinity_cs_model_of_not_generated (no_contradiction : ¬Generated 2) :
    ∃ (A : Type) (S : A → Prop) (E : A → A → Prop),
      Nonempty A ∧ OpenTuring.Theory.NFU.SetModel S E ∧
      OpenTuring.SetTheory.Membership.AdjunctionInfinity E ∧
      OpenTuring.SetTheory.Cantorian.Axiom E := by
  obtain ⟨A,s,ctx,base,total,truthIdentity,retrieve,localRead⟩ :=
    readback_boolean_model_of_not_generated no_contradiction
  exact ⟨A,IsSet ctx,Membership ctx,⟨ctx.tester.truth⟩,
    OpenTuring.Theory.NFU.applicative_model ctx,
    OpenTuring.Theory.NFU.applicative_infinity ctx,
    OpenTuring.Theory.NFU.applicative_cantorian ctx total truthIdentity base retrieve localRead⟩

end NFCS149.Interpretation
