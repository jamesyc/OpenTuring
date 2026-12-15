module
public import OpenTuring.Theory.NFU.TowerOperations
public import OpenTuring.Theory.NFU.TowerClosure

/-! Actual five-residue tower sets and the explicit stratified formulas for
every induction predicate used by the neutral exponential-tower argument. -/
@[expose] public section
namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cardinal.ExponentialTower
open NF (Definable)

namespace SetModel
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

noncomputable def towerClosure : TowerClosure.Model (E := E) (Two E) model.towerOperations.Exp :=
  TowerClosure.construct model (Definable.two 0) model.towerExp_defined

noncomputable def towerRelation :
    Relation model.towerOperations model.towerBase (TowerClosure.Admissible (E := E)) where
  holds := model.towerClosure.holds
  first := model.towerClosure.first
  next := model.towerClosure.next
  inverse := model.towerClosure.inverse model (Definable.two 0) model.towerExp_defined
  induction := model.towerClosure.induction model

theorem towerRelation_defined : TowerClosure.Admissible (E := E) model.towerRelation.holds :=
  model.towerClosure.holds_defined

theorem tower_geTwo_defined : TowerClosure.Admissible (E := E) model.towerRelation.GeTwoProperty :=
  fun _ => Definable.atLeastTwo 0

theorem tower_shift_defined : TowerClosure.Admissible (E := E) model.towerRelation.ShiftProperty := by
  intro tag
  let types : Fin 2 → Int := Fin.cases 1 (fun _ => 0)
  have single : Definable E types (fun args => model.singletons (args 1) = args 0) :=
    (model.singletons_definable.rename types (Fin.cases 1 (fun _ => 0))
      (by intro i; cases i using Fin.cases <;> rfl)).congr (fun _ => Iff.rfl)
  have tagged : Definable E types (fun args => model.towerRelation.holds (args 0) tag) :=
    ((model.towerRelation_defined tag).translate 1).rename types (fun _ => 0) (by intro i; rfl)
  apply (single.and tagged).ex_first.congr
  intro args
  change (∃image, model.singletons (args 0) = image ∧ model.towerRelation.holds image tag) ↔
    model.towerRelation.holds (model.singletons (args 0)) tag
  exact ⟨fun ⟨_,same,property⟩ => same.symm ▸ property,
    fun property => ⟨model.singletons (args 0),rfl,property⟩⟩

theorem tower_noGap_defined : TowerClosure.Admissible (E := E) model.towerRelation.NoGapProperty := by
  intro tag
  let types : Fin 3 → Int := fun _ => 0
  have exponential : Definable E types
      (fun args => model.towerOperations.Exp (args 2) (args 0)) :=
    (model.towerExp_defined.rename types (Fin.cases 2 (fun _ => 0))
      (by intro i; rfl)).congr (fun _ => Iff.rfl)
  have bound : Definable E types (fun args => Injects E (args 0) (args 1)) :=
    Definable.injects 0 1 rfl
  have image := (exponential.and bound).ex_first
  have lower : Definable E (fun _ : Fin 2 => 0) (fun args => Injects E (args 0) (args 1)) :=
    Definable.injects 0 1 rfl
  have each (other : Tag) : Definable E (fun _ : Fin 2 => 0) (fun args =>
      model.towerRelation.holds (args 0) other → Injects E (args 0) (args 1) ∨
        ∃e, model.towerOperations.Exp (args 1) e ∧ Injects E e (args 0)) := by
    have tagged : Definable E (fun _ : Fin 2 => 0)
        (fun args => model.towerRelation.holds (args 0) other) :=
      (model.towerRelation_defined other).rename (fun _ => 0) (fun _ => 0) (by intro i; rfl)
    exact tagged.imp (lower.or image)
  have all := (Definable.finite_all TowerClosure.tags TowerClosure.tags_complete each).all_first
  exact all

theorem tower_unique_defined : TowerClosure.Admissible (E := E) model.towerRelation.UniqueProperty := by
  intro tag
  have each (other : Tag) : Definable E (fun _ : Fin 2 => 0) (fun args =>
      model.towerRelation.holds (args 0) other →
      (Injects E (args 1) (args 0) ∧ Injects E (args 0) (args 1)) → other = tag) := by
    have tagged : Definable E (fun _ : Fin 2 => 0)
        (fun args => model.towerRelation.holds (args 0) other) :=
      (model.towerRelation_defined other).rename (fun _ => 0) (fun _ => 0) (by intro i; rfl)
    have same : Definable E (fun _ : Fin 2 => 0) (fun args =>
        Injects E (args 1) (args 0) ∧ Injects E (args 0) (args 1)) :=
      (Definable.injects 1 0 rfl).and (Definable.injects 0 1 rfl)
    exact tagged.imp (same.imp (Definable.proposition (other = tag)))
  exact (Definable.finite_all TowerClosure.tags TowerClosure.tags_complete each).all_first

end SetModel
end OpenTuring.Theory.NFU
