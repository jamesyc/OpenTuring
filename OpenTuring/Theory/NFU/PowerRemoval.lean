module
public import OpenTuring.Theory.NFU.CardinalOperations
public import OpenTuring.SetTheory.Graphs.Homogeneous.Removal

/-! The empty subset supplies the spare source point needed to remove one
target point from an injection out of a powerset. -/
@[expose] public section
namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership

namespace SetModel
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)
include model

theorem singletons_injects_of_power_adjoin {a b enlarged y : V}
    (extension : Adjoin E a b enlarged)
    (injection : Injects E (model.powerset y) enlarged) :
    Injects E (model.singletons y) a := by
  obtain ⟨graph, valid⟩ := injection
  have included : ∀ x, E x (model.singletons y) → E x (model.powerset y) := by
    intro x hx
    obtain ⟨a, ha, single⟩ := (model.singletons_spec y x).mp hx
    apply (model.powerset_spec y x).mpr
    refine ⟨model.pair_set single, ?_⟩
    intro z hz
    have same : z = a := ((single z).mp hz).elim id id
    exact same.symm ▸ ha
  have spare_mem : E model.empty (model.powerset y) :=
    (model.powerset_spec y model.empty).mpr
      ⟨model.empty_set, fun x hx => (model.empty_spec x hx).elim⟩
  have spare_not_mem : ¬E model.empty (model.singletons y) := by
    intro member
    obtain ⟨x, _, single⟩ := (model.singletons_spec y model.empty).mp member
    exact model.empty_spec x ((single x).mpr (.inl rfl))
  exact model.homogeneousGraphs.injects_remove_adjoin included spare_mem spare_not_mem extension valid

end SetModel
end OpenTuring.Theory.NFU
