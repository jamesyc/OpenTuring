module
public import OpenTuring.Theory.NF.SingletonCardinals
public import OpenTuring.SetTheory.Graphs.PowersetLifting

/-! The strong-extensional specialization of the shared powerset graph
construction. The weak-extensional specialization is supplied by NFU. -/
@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Membership
variable {V : Type u} {E : V → V → Prop}

namespace SetModel
variable (model : SetModel E)

noncomputable def powerGraphs : PowerGraphs (fun _ => True) E := by
  letI := model.nonempty
  exact {
    toSingletonGraphs := model.singletonGraphs
    extensional := fun _ _ spec => model.extensional _ _ spec
    set_defined := fun _ a => (Definable.eq a a rfl).congr (fun _ => ⟨fun _ => trivial, fun _ => rfl⟩)
    singletons_set := fun _ => trivial
    powerset := model.powerset
    powerset_spec := fun a x => (model.powerset_spec a x).trans
      ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
    set_exists_with_set := fun defined => by
      obtain ⟨a, spec⟩ := defined.set_exists model
      exact ⟨a, trivial, spec⟩
    relationImage_exists := fun defined a => by
      obtain ⟨image, spec⟩ := model.relationImage_exists defined a
      exact ⟨image, trivial, spec⟩
    union_exists := fun a => by
      obtain ⟨result, spec⟩ := model.union_exists a
      exact ⟨result, trivial, spec⟩ }

theorem powerset_injects {a b : V} (h : Injects E a b) :
    Injects E (model.powerset a) (model.powerset b) := model.powerGraphs.powerset_injects h

theorem powerset_equinumerous {a b : V} (h : Equinumerous E a b) :
    Equinumerous E (model.powerset a) (model.powerset b) := model.powerGraphs.powerset_equinumerous h

theorem singletons_powerset_exchange (a : V) :
    Equinumerous E (model.singletons (model.powerset a)) (model.powerset (model.singletons a)) :=
  model.powerGraphs.singletons_powerset_exchange a

end SetModel
end OpenTuring.Theory.NF
