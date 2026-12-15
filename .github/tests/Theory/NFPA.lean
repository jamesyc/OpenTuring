module
import OpenTuring.Theory.NF.PAInduction

/-! Full PA on the natural subtype constructed from a pure NF model. -/
set_option warningAsError true

assert_not_imported OpenTuring.SetTheory.Cantorian.Sentence OpenTuring.SetTheory.Cantorian.Extension
assert_not_imported OpenTuring.Theory.NF.CantorianSets OpenTuring.Theory.ZF.Axioms
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic

open OpenTuring.Theory.NF
open OpenTuring.ClassicalProof.Arithmetic

example {V : Type u} {E : V → V → Prop} (model : SetModel E) :
    @PAModel model.naturalSystem.Carrier (model.naturalSystem.paStructure model) :=
  model.naturalSystem.paModel model

#print axioms OpenTuring.Theory.NF.SetModel.naturalSystem_exists
#print axioms OpenTuring.Theory.NF.NaturalSystem.paModel
