module
public import OpenTuring.Theory.NFU.TowerRelation
public import OpenTuring.Theory.NFU.PowerRemoval
public import OpenTuring.Theory.NFU.FiniteComparison
public import OpenTuring.Logic.StratifiedDefinitions.FunctionSubstitution

/-! Denial of the exact adjunction-family Infinity sentence gives a final
tower size below any eligible bound. Every induction used here has an explicit
homogeneous formula, and target-point removal uses an actual set graph. -/
@[expose] public section
namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cardinal.ExponentialTower
open NF (Definable)

namespace SetModel
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

def AllTowerBelow (bound : V) : Prop :=
  ∀a tag, model.towerRelation.holds a tag → Injects E a bound

theorem allTowerBelow_defined : Definable E (fun _ : Fin 1 => 0)
    (fun args => model.AllTowerBelow (args 0)) := by
  have each (tag : Tag) : Definable E (fun _ : Fin 2 => 0) (fun args =>
      model.towerRelation.holds (args 0) tag → Injects E (args 0) (args 1)) := by
    have tower : Definable E (fun _ : Fin 2 => 0)
        (fun args => model.towerRelation.holds (args 0) tag) :=
      (model.towerRelation_defined tag).rename (fun _ => 0) (fun _ => 0) (by intro i; rfl)
    exact tower.imp (Definable.injects 0 1 rfl)
  exact (Definable.finite_all TowerClosure.tags TowerClosure.tags_complete each).all_first

/-- A bound with two points and an embedding into a singleton image has a
last tower size, if no adjunction-family Infinity witness exists. -/
theorem terminal_tower_of_not_infinity (denied : ¬AdjunctionInfinity E)
    {bound imageSource : V} (large : AtLeastTwo E bound)
    (imageBound : Injects E bound (model.singletons imageSource)) :
    ∃tau tag, model.towerRelation.holds tau tag ∧ Injects E tau bound ∧
      ∀e, model.towerOperations.Exp tau e → ¬Injects E e bound := by
  classical
  let graphs := model.homogeneousGraphs
  let relation := model.towerRelation
  let operations := model.towerOperations
  apply Classical.byContradiction
  intro noTerminal
  have advanceBound (a : V) (tag : Tag) (tagged : relation.holds a tag)
      (below : Injects E a bound) :
      ∃e, operations.Exp a e ∧ Injects E e bound := by
    apply Classical.byContradiction
    intro noAdvance
    exact noTerminal ⟨a,tag,tagged,below,fun e exponential small => noAdvance ⟨e,exponential,small⟩⟩
  have boundDefined : TowerClosure.Admissible (E := E)
      (fun a _ => Injects E a bound) := by
    intro tag
    have body : Definable E (fun _ : Fin 2 => 0) (fun args => Injects E (args 1) (args 0)) :=
      Definable.injects 1 0 rfl
    exact body.fix_first bound
  have allBound : model.AllTowerBelow bound := by
    apply relation.induction (fun a _ => Injects E a bound) boundDefined
    · intro a two
      exact model.two_injects_atLeastTwo two large
    · intro a e tag tagged ih exponential
      obtain ⟨e',exponential',small⟩ := advanceBound a tag tagged ih
      exact graphs.injects_trans (operations.exp_mono exponential exponential' (graphs.injects_refl a)) small
  obtain ⟨x,y,_,_,different⟩ := large
  obtain ⟨twoObject,two⟩ := model.two_exists different
  have twoTagged : relation.holds twoObject .zero := relation.first two
  have predicateDefined : Definable E (fun _ : Fin 1 => 0)
      (fun args => Subset E (args 0) bound → ¬model.AllTowerBelow (args 0)) :=
    (Definable.subset_to_parameter 0 bound).imp model.allTowerBelow_defined.not
  have base : ∀a, Empty E a → Subset E a bound → ¬model.AllTowerBelow a := by
    intro a empty _ all
    obtain ⟨x,_,member,_,_⟩ := two.atLeastTwo.mono (all twoObject .zero twoTagged)
    exact empty x member
  have step : ∀a x enlarged,
      (Subset E a bound → ¬model.AllTowerBelow a) → Adjoin E a x enlarged →
      Subset E enlarged bound → ¬model.AllTowerBelow enlarged := by
    intro a x enlarged ih extension included all
    apply ih (fun z member => included z ((extension z).mpr (.inl member)))
    intro k tag tagged
    have towardBound : Injects E k bound := graphs.injects_trans (all k tag tagged)
      (graphs.injects_of_subset included)
    obtain ⟨e,exponential⟩ := operations.exp_exists (graphs.injects_trans towardBound imageBound)
    have eTagged := relation.next tagged exponential
    obtain ⟨y,first,second⟩ := exponential
    have powerBound : Injects E (model.powerset y) enlarged :=
      graphs.injects_trans second.2 (all e tag.next eTagged)
    exact graphs.injects_trans first.1
      (model.singletons_injects_of_power_adjoin extension powerBound)
  exact model.finite_induction_of_not_infinity denied predicateDefined base step
    bound (fun _ h => h) allBound

end SetModel
end OpenTuring.Theory.NFU
