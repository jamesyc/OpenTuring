module
public import OpenTuring.Calculus.CGB2.Semantics.WitnessHulls
public import OpenTuring.Calculus.CGB2.Semantics.FoundationRelationCompiler
public import OpenTuring.Calculus.CGB2.Semantics.GateValidity
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Semantics
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- The native gate schema yields the shared pointed definable hull
principle on the original membership structure.  The fresh hull variable
is the numerical matrix code itself; its freshness is proved from coding
bounds and never assumed as a model property. -/
theorem gateHull_of_gateValid {V : Type} [SetStructure V] [Nonempty V]
    (gate : GateValid (fun x y : V => x ∈ y)) : OpenTuring.GateModel.GateHull V := by
  apply OpenTuring.GateModel.GateHull.ofWitnessHulls
  intro R definable seed
  obtain ⟨p, s, matrix⟩ := matrix_of_defRel (defRel_of_foundation definable)
  have lower : 2 ≤ p.code := code_at_least_two p
  have notZero : p.code ≠ 0 := by omega
  have notOne : p.code ≠ 1 := by omega
  apply Gate.witness_hull (a := p.code) (s := s) notZero notOne ?_ gate seed
  intro t frame
  let reset := OpenTuring.Store.set t p.code (s p.code)
  have fixed : ∀ i, 2 ≤ i → reset i = s i := by
    intro i hi
    by_cases isHull : i = p.code
    · subst i
      simp only [reset, OpenTuring.Store.set, ite_true]
    · simp only [reset, OpenTuring.Store.set, isHull, ite_false]
      exact frame i (by omega) (by omega) isHull
  have converted := matrix reset fixed
  have atZero : reset 0 = t 0 := by
    simp only [reset, OpenTuring.Store.set, Ne.symm notZero, ite_false]
  have atOne : reset 1 = t 1 := by
    simp only [reset, OpenTuring.Store.set, Ne.symm notOne, ite_false]
  rw [atZero, atOne] at converted
  exact (holds_update_at_code (fun x y : V => x ∈ y) p t (s p.code)).symm.trans converted

variable {V : Type} [SetStructure V] [Nonempty V]

theorem gateHull_iff_gateValid :
    OpenTuring.GateModel.GateHull V ↔ GateValid (fun x y : V => x ∈ y) :=
  ⟨fun hull => @gateValid_of_gateHull V _ hull, gateHull_of_gateValid⟩

end OpenTuring.Calculus.CGB2.Semantics
