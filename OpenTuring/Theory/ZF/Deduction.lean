module
public import OpenTuring.Theory.ZF.Axioms
public import OpenTuring.Logic.Membership.EqualityDerivations

/-! The deductive equality capability supplied by the selected ZF axiom package. -/
@[expose] public section
namespace OpenTuring.Theory.ZF

open OpenTuring.Logic.Membership

theorem equalityDerivations : Theory.EqualityDerivations Axiom :=
  .of_axioms (Or.inl (by simp [FixedAxiom])) (Or.inl (by simp [FixedAxiom]))
    (Or.inl (by simp [FixedAxiom])) (Or.inl (by simp [FixedAxiom]))

end OpenTuring.Theory.ZF
