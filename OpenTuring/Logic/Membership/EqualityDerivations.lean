module
public import OpenTuring.Logic.Membership.Equality
public import OpenTuring.Logic.Membership.Deduction

/-! Equality as a deductive capability, independent of the presentation of axioms. -/
@[expose] public section

namespace OpenTuring.Logic.Membership.Theory

structure EqualityDerivations (T : Theory) : Prop where
  refl : T.Derives fixedRefl
  symm : T.Derives fixedSym
  trans : T.Derives fixedTrans
  membership : T.Derives fixedEqElem

theorem EqualityDerivations.of_axioms {T : Theory}
    (refl : T fixedRefl) (symm : T fixedSym) (trans : T fixedTrans)
    (membership : T fixedEqElem) : EqualityDerivations T :=
  ⟨.of_axiom refl, .of_axiom symm, .of_axiom trans, .of_axiom membership⟩

theorem EqualityDerivations.mono {T U : Theory} (eqs : EqualityDerivations T)
    (included : ∀ p, T p → U p) : EqualityDerivations U :=
  ⟨eqs.refl.mono included, eqs.symm.mono included, eqs.trans.mono included,
    eqs.membership.mono included⟩

end OpenTuring.Logic.Membership.Theory
