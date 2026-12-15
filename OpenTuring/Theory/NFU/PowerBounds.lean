module
public import OpenTuring.Theory.NFU.SmallCardinals

/-! The first cardinal bound for the Boolean interpretation. It uses only
NFU powerset/singleton constructions and the universal-set inclusion. -/
@[expose] public section
namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Membership

namespace SetModel
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

theorem doubleSingleton_power_bound {universalSet : V} (universal : ∀ x, E x universalSet) :
    Injects E (model.powerset (model.singletons (model.singletons universalSet)))
      (model.singletons (model.singletons universalSet)) := by
  let graphs := model.homogeneousGraphs
  have inclusion : Injects E (model.powerset universalSet) universalSet :=
    graphs.injects_of_subset (fun x _ => universal x)
  have outer : Injects E (model.powerset (model.singletons (model.singletons universalSet)))
      (model.singletons (model.powerset (model.singletons universalSet))) :=
    (graphs.equinumerous_symm (model.singletons_powerset_exchange (model.singletons universalSet))).toInjects
  have inner : Injects E (model.singletons (model.powerset (model.singletons universalSet)))
      (model.singletons (model.singletons (model.powerset universalSet))) :=
    model.singletonGraphs.singletons_injects (graphs.equinumerous_symm (model.singletons_powerset_exchange universalSet)).toInjects
  exact graphs.injects_trans outer (graphs.injects_trans inner
    (model.singletonGraphs.singletons_injects (model.singletonGraphs.singletons_injects inclusion)))

end SetModel
end OpenTuring.Theory.NFU
