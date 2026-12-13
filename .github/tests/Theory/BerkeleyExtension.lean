module
import OpenTuring.Theory.Berkeley.AxiomSemantics

set_option warningAsError true

assert_not_imported OpenTuring.Theory.ZF.Axioms OpenTuring.Theory.Berkeley.ZF

open OpenTuring.Logic.Membership OpenTuring.Theory.Berkeley

universe u

example (base : Theory) (p : Formula) :
    OpenTuring.Theory.Berkeley.Membership.withBerkeley base p ↔ base p ∨ p = berkeleyAxiom := Iff.rfl

-- The carrier may live above Type 0; no universe lowering is required.
example (base : Theory) (E : Type u → Type u → Prop) :
    (OpenTuring.Theory.Berkeley.Membership.withBerkeley base).AssignmentValid E ↔ base.AssignmentValid E ∧ ∃ omega delta, IsBerkeley E omega delta :=
  OpenTuring.Theory.Berkeley.Membership.models_withBerkeley_iff (E := E) base ⟨PUnit.{u + 1}⟩
