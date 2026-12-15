module
public import OpenTuring.Theory.NFU.SingletonCardinals
public import OpenTuring.SetTheory.Graphs.PowersetLifting

/-! Powerset covariance and singleton/powerset exchange for Boolean sets.
All internal graphs are constructed by the shared weak-extensional proof. -/
@[expose] public section
namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Membership
open NF (PowerGraphs)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]

namespace SetModel
variable (model : SetModel S E)

noncomputable def powerGraphs : PowerGraphs S E where
  toSingletonGraphs := model.singletonGraphs
  extensional := model.extensional
  set_defined := model.set_defined
  singletons_set := model.singletons_set
  powerset := model.powerset
  powerset_spec := model.powerset_spec
  set_exists_with_set := model.set_exists
  relationImage_exists := model.relationImage_exists
  union_exists := model.union_exists

theorem powerset_injects {a b : V} (h : Injects E a b) :
    Injects E (model.powerset a) (model.powerset b) := model.powerGraphs.powerset_injects h

theorem powerset_equinumerous {a b : V} (h : Equinumerous E a b) :
    Equinumerous E (model.powerset a) (model.powerset b) := model.powerGraphs.powerset_equinumerous h

theorem singletons_powerset_exchange (a : V) :
    Equinumerous E (model.singletons (model.powerset a)) (model.powerset (model.singletons a)) :=
  model.powerGraphs.singletons_powerset_exchange a

end SetModel
end OpenTuring.Theory.NFU
