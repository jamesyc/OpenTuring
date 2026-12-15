module
public import OpenTuring.Theory.NFU.FunctionBounds
public import OpenTuring.Theory.NFU.TowerTerminal

/-! The precise adjunction-family Infinity statement in Boolean applicative
models. The proof uses five actual least families, stratified finite induction
under denial, and the two actual graph bounds. Infinity is not a field of the
core NFU model or an assumption of the applicative interpretation. -/
@[expose] public section
namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cardinal.ExponentialTower

namespace SetModel
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

/-- The extra function-model bound, together with the core NFU axioms,
forces the exact internally stated Infinity property. -/
theorem adjunctionInfinity_of_function_bound {universalSet : V}
    (universal : ∀x, E x universalSet)
    (graphBound : Injects E (model.singletons (model.singletons universalSet))
      (model.powerset (model.powerset (model.powerset universalSet)))) : AdjunctionInfinity E := by
  classical
  apply Classical.byContradiction
  intro denied
  have different : model.empty ≠ model.singleton model.empty := by
    intro same
    have member := (model.mem_singleton model.empty model.empty).mpr rfl
    rw [← same] at member
    exact model.empty_spec model.empty member
  have large : AtLeastTwo E universalSet :=
    ⟨model.empty,model.singleton model.empty,universal _,universal _,different⟩
  have largeBound := model.atLeastTwo_singletons (model.atLeastTwo_singletons large)
  obtain ⟨tau,tag,tagged,below,terminal⟩ := model.terminal_tower_of_not_infinity denied largeBound
    (model.homogeneousGraphs.injects_refl (model.singletons (model.singletons universalSet)))
  exact model.towerRelation.contradiction model.tower_geTwo_defined model.tower_shift_defined
    model.tower_noGap_defined model.tower_unique_defined universalSet
    (model.comparable_of_not_infinity denied) (model.doubleSingleton_power_bound universal)
    graphBound tagged below terminal

end SetModel

open OpenTuring.Calculus.Applicative.Splitting
open OpenTuring.Calculus.Applicative.Stratified
open OpenTuring.SetTheory.Applicative.BooleanMembership

/-- Full internal adjunction Infinity follows from the Boolean applicative
laws. In particular, external infinitude of the carrier is never substituted
for an internal family witnessing the sentence. -/
theorem applicative_infinity {A : Type u} {s : Signature A} (ctx : BooleanContext s) :
    AdjunctionInfinity (Membership ctx) := by
  letI : Nonempty A := ⟨ctx.tester.truth⟩
  let model := applicative_model ctx
  exact model.adjunctionInfinity_of_function_bound model.universalSet_spec
    (FunctionModel.doubleSingleton_function_bound ctx model.universalSet_spec)

end OpenTuring.Theory.NFU
