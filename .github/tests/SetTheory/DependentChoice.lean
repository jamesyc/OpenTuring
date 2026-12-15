module
import OpenTuring.SetTheory.Choice.PointedSentence

set_option warningAsError true in
assert_not_imported OpenTuring.SetTheory.Choice.FromChoice OpenTuring.SetTheory.Choice.DependentChoice
  OpenTuring.SetTheory.Choice.OrdinalEnumeration Foundation.FirstOrder.SetTheory.ZF.ZF

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.SetTheory.Choice

example {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    (base : SetTheory) :
    V↓[ℒₛₑₜ] ⊧* OpenTuring.SetTheory.Choice.Foundation.withPointedDC base ↔ V↓[ℒₛₑₜ] ⊧* base ∧ PointedDC V :=
  OpenTuring.SetTheory.Choice.Foundation.models_withPointedDC_iff base
