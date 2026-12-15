module
import OpenTuring.Theory.NFU.RecurrentPatterns

/-! A single coherent recurrent class, with all internal quantifiers visible. -/
set_option warningAsError true
assert_not_imported OpenTuring.Theory.NFU.Infinity OpenTuring.Theory.NFU.FixedZF
assert_not_imported OpenTuring.Theory.ZF.Axioms Foundation.FirstOrder.SetTheory.ZF.Model

open OpenTuring.Theory
open OpenTuring.SetTheory.Membership
variable {V : Type} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : NFU.SetModel S E) (cs : OpenTuring.SetTheory.Cantorian.Axiom E)

example (b : model.FixedRelation) :
    ∃trace, S trace ∧ ∀domain beta : model.FixedPoint,
      Ordinal model.FixedMembership beta →
        ∃index : model.FixedPoint, Ordinal model.FixedMembership index ∧ model.FixedMembership beta index ∧
          ∀x : model.FixedPoint, model.FixedMembership x domain →
            (E x.val trace ↔ b.holds x index) :=
  model.coherent_recurrent_pattern cs b

#print axioms OpenTuring.Theory.NFU.SetModel.coherent_recurrent_pattern
#print axioms OpenTuring.Theory.NFU.SetModel.coherent_recurrent_class
