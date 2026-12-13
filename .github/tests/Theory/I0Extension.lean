module
import OpenTuring.Theory.I0.Extension

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.I0.ZF OpenTuring.Theory.I0.ZFC
  Foundation.FirstOrder.SetTheory.ZF.Basic Foundation.FirstOrder.SetTheory.ZF.Model
  Foundation.FirstOrder.SetTheory.ZF.ZF

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.Theory.I0

example (base : SetTheory) : properUltrapowerSentence ∈ OpenTuring.Theory.I0.Foundation.withI0 base := .inr rfl

example (base : SetTheory) {V : Type*} [SetStructure V] [Nonempty V] :
    V↓[ℒₛₑₜ] ⊧* OpenTuring.Theory.I0.Foundation.withI0 base ↔
      V↓[ℒₛₑₜ] ⊧* base ∧ V↓[ℒₛₑₜ] ⊧ properUltrapowerSentence :=
  OpenTuring.Theory.I0.Foundation.models_withI0_iff base
