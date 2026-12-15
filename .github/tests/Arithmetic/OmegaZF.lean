module
import OpenTuring.Arithmetic.OmegaZF

set_option warningAsError true in
assert_not_imported OpenTuring.Arithmetic.OmegaZFC OpenTuring.SetTheory.ExpandedZFCContext
  OpenTuring.SetTheory.Membership.ZFC

open OpenTuring.Logic.FirstOrder OpenTuring.Logic.FirstOrder.Expanded

example {V : Type} {E : V → V → Prop} (model : ZFModel E) :
    GuardedArithmeticModel E (fun _ _ => False) (ZFModel E) :=
  GuardedArithmeticModel.ofZF model
