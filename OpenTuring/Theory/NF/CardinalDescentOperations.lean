module
public import OpenTuring.Theory.NF.SingletonCardinals
public import OpenTuring.Theory.NF.PowerCardinals
public import OpenTuring.Theory.NF.Injections
public import OpenTuring.SetTheory.Cardinal.TaggedDescent

/-! All represented cardinal operations used by the three-tag descent are
constructed from pure NF. This adapter contains no Infinity premise. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Membership

variable {V : Type u} {E : V → V → Prop}

noncomputable def SetModel.cardinalDescentOperations (model : SetModel E)
    (universalSet : V) (universal : ∀ x, E x universalSet) :
    OpenTuring.SetTheory.Cardinal.TaggedDescent.Operations V where
  below := Injects E
  same := Equinumerous E
  singleton := model.singletons
  power := model.powerset
  universalSet := universalSet
  same_refl := model.homogeneousGraphs.equinumerous_refl
  same_symm := model.homogeneousGraphs.equinumerous_symm
  same_trans := model.homogeneousGraphs.equinumerous_trans
  same_below := Equinumerous.toInjects
  below_trans := model.homogeneousGraphs.injects_trans
  singleton_same := model.singletonGraphs.singletons_equinumerous
  singleton_reflect_same := model.singletonGraphs.singletons_reflect_equinumerous
  singleton_reflect_below := model.singletonGraphs.singletons_reflect_injects
  singleton_bound := fun _ => model.singletonGraphs.singletons_injects (model.homogeneousGraphs.injects_of_subset (fun x _ => universal x))
  power_same := model.powerset_equinumerous
  power_below := model.powerset_injects
  exchange := model.singletons_powerset_exchange
  power_universalSet := model.powerset_universal universal
  diagonal := model.powerset_not_injects_singletons
  singleton_preimage := model.singletonGraphs.singletons_preimage

end OpenTuring.Theory.NF
