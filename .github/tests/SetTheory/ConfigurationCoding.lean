module
import OpenTuring.SetTheory.ConfigurationCoding

set_option warningAsError true

assert_not_imported OpenTuring.Theory.ZF.Axioms OpenTuring.Theory.ZF.Basic

open OpenTuring.SetTheory.Arithmetic

example {V : Type} (E : V → V → Prop) (s : OpenTuring.Logic.FirstOrder.Internal.Configuration V) :
    Valid E s ↔ NatObject E s.state ∧ NatObject E s.left ∧ NatObject E s.right := Iff.rfl
