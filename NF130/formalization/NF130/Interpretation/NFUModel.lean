module
public import NF130.Interpretation.SplitModel
public import OpenTuring.Theory.NFU.Infinity

/-! External interpretation at the exact intermediate theory NFU + Infinity.
Sethood is guarded, so this is not yet the pure NF consistency theorem. -/
@[expose] public section

namespace NF130.Interpretation
open OpenTuring.Calculus.Applicative.Stratified
open OpenTuring.SetTheory.Applicative.BooleanMembership
open OpenTuring.SetTheory.Membership (AdjunctionInfinity)
open OpenTuring.Theory.NFU (SetModel applicative_model applicative_infinity)

/-- A derivation-free alarm yields a nonempty model with the internal
adjunction-family form of Infinity, without an extra Cantorian axiom. -/
theorem nfu_infinity_of_not_generated (no : ¬ Calculus.Generated 2) :
    ∃ (V : Type) (S : V → Prop) (mem : V → V → Prop),
      Nonempty V ∧ SetModel S mem ∧ AdjunctionInfinity mem := by
  obtain ⟨V,s,laws,_,_,_,⟨tester⟩⟩ := split_basis_of_not_generated no
  let ctx := BooleanContext.ofTester tester laws
  exact ⟨V, IsSet ctx, Membership ctx, ⟨tester.truth⟩, applicative_model ctx,
    applicative_infinity ctx⟩

end NF130.Interpretation
