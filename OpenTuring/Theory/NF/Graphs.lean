module
public import OpenTuring.Theory.NF.Semantics
public import OpenTuring.SetTheory.Membership.Bijection
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.Types

/-! Stratified pair formulas and reversal of internal set graphs in pure NF.
These constructions require no Cantorian-sets axiom. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership

private def inverseGraphBody : ScopedFormula 2 :=
  .ex (.ex (.both
    (.ex (.both (.memAt (0 : Fin 5) 4) (.orderedPair 2 1 0)))
    (.orderedPair 0 1 2)))

private theorem inverseGraphBody_stratified : Stratified inverseGraphBody.formula := by
  refine ⟨fun i => if i = 0 then 2 else 3, 0, 0, ⟨2, rfl, ?_⟩, ?_⟩
  · apply stratifiedAt_orderedPair <;> rfl
  · apply stratifiedAt_orderedPair <;> rfl

variable {V : Type u} {E : V → V → Prop}

/-- Pure stratified comprehension constructs the inverse relation as a set. -/
theorem SetModel.inverseGraph_exists (model : SetModel E) (graph : V) :
    ∃ inverse, InverseGraph E graph inverse := by
  obtain ⟨inverse, spec⟩ := model.comprehension inverseGraphBody.formula
    inverseGraphBody_stratified (fun _ => graph)
  refine ⟨inverse, fun p => (spec p).trans ?_⟩
  simp [inverseGraphBody, pushValue, At]

/-- A pure NF model supplies an internal inverse for every internal bijection. -/
theorem SetModel.inverseBijection_exists (model : SetModel E) {source target graph : V}
    (bijection : Bijection E source target graph) :
    ∃ inverse, InverseGraph E graph inverse ∧ Bijection E target source inverse := by
  obtain ⟨inverse, reversal⟩ := model.inverseGraph_exists graph
  exact ⟨inverse, reversal, bijection.inverse model.pair_exists reversal⟩

end OpenTuring.Theory.NF
