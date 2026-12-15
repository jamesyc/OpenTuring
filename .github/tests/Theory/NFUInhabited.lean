module
import OpenTuring.Theory.NFU.Axioms

/-! Nonemptiness is part of the first-order interface, not a consequence
of the raw NFU operations. -/
set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NF.Semantics
assert_not_imported OpenTuring.SetTheory.Cantorian.Basic OpenTuring.Theory.NFU.Infinity

open OpenTuring.Theory.NFU

example (S : Empty → Prop) (E : Empty → Empty → Prop) :
    SetModel S E ∧ ¬ InhabitedSetModel S E := by
  constructor
  · constructor
    · intro x; exact nomatch x
    · intro a; exact nomatch a
    · intro p h env; exact nomatch env 0
  · intro model
    obtain ⟨x⟩ := model.nonempty
    exact nomatch x

example {V : Type u} (S : V → Prop) (E : V → V → Prop) :
    InhabitedSetModel S E ↔ Nonempty V ∧ ∀p, Axiom p → ∀env : Nat → V, p.eval S E env :=
  inhabitedSetModel_iff_valid_axioms

example {V : Type u} {S : V → Prop} {E : V → V → Prop}
    (model : SetModel S E) (h : Nonempty V) : SetModel S E :=
  (model.withNonempty h).toSetModel

#print axioms OpenTuring.Theory.NFU.inhabitedSetModel_iff_valid_axioms
