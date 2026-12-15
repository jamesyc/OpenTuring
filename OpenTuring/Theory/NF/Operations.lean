module
public import OpenTuring.Theory.NF.Graphs

/-! Set operations obtained from pure stratified comprehension.
The resulting capabilities reuse the membership library's neutral operations
record. No Separation or Replacement schema is silently added. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership

variable {V : Type u} {E : V → V → Prop}

namespace SetModel
variable (model : SetModel E)
include model

theorem adjoin_exists (a x : V) : ∃ result, ∀ y, E y result ↔ E y a ∨ y = x := by
  obtain ⟨result, spec⟩ := model.comprehension (.or (.mem 0 1) (.eq 0 2))
    ⟨fun i => if i = 1 then 1 else 0, rfl, rfl⟩ (pushValue (fun _ => x) a)
  exact ⟨result, spec⟩

theorem remove_exists (a x : V) : ∃ result, ∀ y, E y result ↔ E y a ∧ y ≠ x := by
  obtain ⟨result, spec⟩ := model.comprehension (.and (.mem 0 1) (Neg (.eq 0 2)))
    ⟨fun i => if i = 1 then 1 else 0, rfl, rfl, trivial⟩ (pushValue (fun _ => x) a)
  exact ⟨result, spec⟩

theorem intersection_exists (a b : V) :
    ∃ result, ∀ x, E x result ↔ E x a ∧ E x b := by
  obtain ⟨result, spec⟩ := model.comprehension (.and (.mem 0 1) (.mem 0 2))
    ⟨fun i => if i = 0 then 0 else 1, rfl, rfl⟩ (pushValue (fun _ => b) a)
  exact ⟨result, spec⟩

theorem union_exists (a : V) : ∃ result, ∀ x, E x result ↔ ∃ y, E y a ∧ E x y := by
  obtain ⟨result, spec⟩ := model.comprehension (.ex (.and (.mem 0 2) (.mem 1 0)))
    ⟨fun i => if i = 0 then 0 else 2, 1, rfl, rfl⟩ (fun _ => a)
  exact ⟨result, spec⟩

theorem power_exists (a : V) : ∃ result, ∀ x, E x result ↔ Subset E x a := by
  obtain ⟨result, spec⟩ := model.comprehension (.all (.imp (.mem 0 1) (.mem 0 2)))
    ⟨fun _ => 1, 0, rfl, rfl⟩ (fun _ => a)
  exact ⟨result, spec⟩

/-- NF supplies the neutral finite set operations, with no additional schemas. -/
theorem operations : Operations E :=
  ⟨model.extensional, model.empty_exists, model.pair_exists,
    model.power_exists, model.union_exists⟩

private def graphImageBody : ScopedFormula 3 :=
  .ex (.both (.memAt (0 : Fin 4) 3) (.graphAt 2 0 1))

omit model in
private theorem graphImageBody_stratified : Stratified graphImageBody.formula := by
  refine ⟨fun i => if i = 1 then 3 else if i = 2 then 1 else 0, 0, rfl, ?_⟩
  apply stratifiedAt_graphAt <;> rfl

/-- Images of arbitrary internal relations exist; functionality is unnecessary. -/
theorem graphImage_exists (graph source : V) :
    ∃ image, ∀ y, E y image ↔ ∃ x, E x source ∧ At E graph x y := by
  obtain ⟨image, spec⟩ := model.comprehension graphImageBody.formula
    graphImageBody_stratified (pushValue (fun _ => source) graph)
  refine ⟨image, fun y => (spec y).trans ?_⟩
  simp [graphImageBody, pushValue]

end SetModel
end OpenTuring.Theory.NF
