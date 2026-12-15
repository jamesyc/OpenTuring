module
import OpenTuring.Theory.NF.Cantorian

/-! Singleton and inverse-graph constructions require only the pure NF model. -/
set_option warningAsError true

assert_not_imported OpenTuring.SetTheory.Cantorian.Sentence
assert_not_imported OpenTuring.SetTheory.Cantorian.Extension OpenTuring.Theory.NF.CantorianSets
assert_not_imported OpenTuring.Theory.ZF.Axioms Foundation.FirstOrder.Arithmetic.Basic

open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cantorian
open OpenTuring.Theory.NF

example {V : Type u} {E : V → V → Prop} (model : SetModel E) (a : V) :
    ∃ image, SingletonImage E a image := model.singletonImage_exists a

example {V : Type u} {E : V → V → Prop} (model : SetModel E) (graph : V) :
    ∃ inverse, InverseGraph E graph inverse := model.inverseGraph_exists graph

example {V : Type u} {E : V → V → Prop} (model : SetModel E) {a : V}
    (h : IsStronglyCantorian E a) : IsCantorian E a :=
  model.stronglyCantorian_implies_cantorian h

example {V : Type u} {E : V → V → Prop} (model : SetModel E) {a image graph : V}
    (imageSpec : SingletonImage E a image) (bijection : Bijection E image a graph) :
    IsCantorian E a := model.cantorian_of_reverseBijection imageSpec bijection

#print axioms OpenTuring.Theory.NF.SetModel.inverseGraph_exists
#print axioms OpenTuring.Theory.NF.SetModel.cantorian_of_reverseBijection
#print axioms OpenTuring.Theory.NF.SetModel.stronglyCantorian_implies_cantorian
