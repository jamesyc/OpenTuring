module
public import OpenTuring.Theory.NFU.SmallCardinals
public import OpenTuring.SetTheory.Cardinal.ExponentialTower

/-! The exponential-tower operations and base sizes supplied by actual NFU
set graphs. The model interface retains only guarded extensionality and
stratified comprehension. -/
@[expose] public section
namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cardinal.ExponentialTower
open NF (Definable)

namespace SetModel
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

noncomputable def towerOperations : Operations V where
  below := Injects E
  singleton := model.singletons
  power := model.powerset
  below_refl := model.homogeneousGraphs.injects_refl
  below_trans := model.homogeneousGraphs.injects_trans
  singleton_below := model.singletonGraphs.singletons_injects
  singleton_reflect := model.singletonGraphs.singletons_reflect_injects
  power_below := model.powerset_injects
  exchange_forward := fun a => (model.singletons_powerset_exchange a).toInjects
  exchange_backward := fun a =>
    (model.homogeneousGraphs.equinumerous_symm (model.singletons_powerset_exchange a)).toInjects
  diagonal := model.powerset_not_injects_singletons
  singleton_preimage := fun bound => by
    obtain ⟨y,same⟩ := model.singletonGraphs.singletons_preimage bound
    exact ⟨y,same.toInjects,(model.homogeneousGraphs.equinumerous_symm same).toInjects⟩

noncomputable def towerBase : Base model.towerOperations where
  Two := Two E
  GeTwo := AtLeastTwo E
  two_geTwo := Two.atLeastTwo
  two_below := model.two_injects_atLeastTwo
  singleton_two := model.two_singletons
  two_exp := fun {a} two => by
    refine ⟨model.powerset a,a,?_,model.towerOperations.same_refl _⟩
    exact ⟨model.two_injects_atLeastTwo two (model.two_singletons two).atLeastTwo,
      model.two_injects_atLeastTwo (model.two_singletons two) two.atLeastTwo⟩
  exp_geTwo := fun {a b} large exponential => by
    obtain ⟨y,equivalent,power⟩ := exponential
    have singleLarge := large.mono equivalent.1
    have yLarge := model.atLeastTwo_of_singletons singleLarge
    obtain ⟨x,z,_,hx,hz,_,different,_,_⟩ := model.atLeastThree_powerset yLarge
    exact (show AtLeastTwo E (model.powerset y) from ⟨x,z,hx,hz,different⟩).mono power.2
  exp_not_below_two := fun {a b c} large exponential two bound => by
    obtain ⟨y,equivalent,power⟩ := exponential
    have yLarge := model.atLeastTwo_of_singletons (large.mono equivalent.1)
    exact model.powerset_not_injects_two yLarge two
      (model.homogeneousGraphs.injects_trans power.2 bound)

/-- Typed exponentiation is homogeneous in its endpoints; its witness and
the selected singleton/power objects retain the lower type. -/
theorem towerExp_defined : Definable E (fun _ : Fin 2 => 0)
    (fun args => model.towerOperations.Exp (args 0) (args 1)) := by
  let types : Fin 5 → Int := Fin.cases 0 (Fin.cases 0 (Fin.cases (-1) (fun _ => 0)))
  have single : Definable E types (fun args => model.singletons (args 2) = args 1) := by
    have h := (model.singletons_definable.translate (-1)).rename types
      (Fin.cases (2 : Fin 5) (fun _ => 1)) (by intro i; cases i using Fin.cases <;> rfl)
    exact h.congr (fun _ => Iff.rfl)
  have power : Definable E types (fun args => model.powerset (args 2) = args 0) := by
    have h := (model.powerset_definable.translate (-1)).rename types
      (Fin.cases (2 : Fin 5) (fun _ => 0)) (by intro i; cases i using Fin.cases <;> rfl)
    exact h.congr (fun _ => Iff.rfl)
  have first := (Definable.injects (E := E) (types := types) 3 1 rfl).and
    (Definable.injects (E := E) 1 3 rfl)
  have second := (Definable.injects (E := E) (types := types) 4 0 rfl).and
    (Definable.injects (E := E) 0 4 rfl)
  apply (single.and (power.and (first.and second))).ex_first.ex_first.ex_first.congr
  intro args
  change (∃y image p, model.singletons y = image ∧ model.powerset y = p ∧
    (Injects E (args 0) image ∧ Injects E image (args 0)) ∧
    (Injects E (args 1) p ∧ Injects E p (args 1))) ↔ _
  constructor
  · rintro ⟨y,image,p,rfl,rfl,first,second⟩
    exact ⟨y,first,second⟩
  · rintro ⟨y,first,second⟩
    exact ⟨y,model.singletons y,model.powerset y,rfl,rfl,first,second⟩

end SetModel
end OpenTuring.Theory.NFU
