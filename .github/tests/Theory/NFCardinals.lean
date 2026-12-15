module
import OpenTuring.Theory.NF.CardinalDescentOperations

/-! Cardinal operations are constructed independently of CS and Infinity. -/
set_option warningAsError true

assert_not_imported OpenTuring.SetTheory.Cantorian.Sentence OpenTuring.Theory.NF.CantorianSets
assert_not_imported OpenTuring.Theory.NF.FiniteCardinal.Peano OpenTuring.Theory.NF.FunctionChart
assert_not_imported OpenTuring.Theory.ZF.Axioms Foundation.FirstOrder.Arithmetic.Basic

open OpenTuring.SetTheory.Membership
open OpenTuring.Theory.NF

example {V : Type u} {E : V → V → Prop} (model : SetModel E) (a : V) :
    ¬Injects E (model.powerset a) (model.singletons a) :=
  model.powerset_not_injects_singletons a

example {V : Type u} {E : V → V → Prop} (model : SetModel E) (a : V) :
    Equinumerous E (model.singletons (model.powerset a)) (model.powerset (model.singletons a)) :=
  model.singletons_powerset_exchange a

theorem nf_singleton_reflect {V : Type u} {E : V → V → Prop} (model : SetModel E) {a b : V}
    (h : Injects E (model.singletons a) (model.singletons b)) : Injects E a b :=
  model.singletonGraphs.singletons_reflect_injects h

example {V : Type u} {E : V → V → Prop} (model : SetModel E)
    (universalSet : V) (universal : ∀ x, E x universalSet) :
    Nonempty (OpenTuring.SetTheory.Cardinal.TaggedDescent.Operations V) :=
  ⟨model.cardinalDescentOperations universalSet universal⟩

#print axioms OpenTuring.Theory.NF.SetModel.powerset_not_injects_singletons
#print axioms nf_singleton_reflect
#print axioms OpenTuring.Theory.NF.SetModel.singletons_powerset_exchange
#print axioms OpenTuring.Theory.NF.SetModel.cardinalDescentOperations
