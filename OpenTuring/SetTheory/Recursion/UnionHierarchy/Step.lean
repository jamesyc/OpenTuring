module
public import OpenTuring.SetTheory.Recursion.UnionHierarchySyntax

/-! A single successor/limit hierarchy step and its formula reading in a
Foundation model of Zermelo set theory. Ordinal recursion is a separate import. -/
@[expose] public section

namespace OpenTuring.SetTheory.Recursion.UnionHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- Use the seed at zero, the supplied operation at successors, and union at limits. -/
noncomputable def step (next : V → V) (base history : V) : V := by
  classical
  exact if lh history = ∅ then base
    else if lh history = succ (⋃ˢ lh history) then next (znth history (⋃ˢ lh history))
    else ⋃ˢ range history

theorem step_of_zero (next : V → V) (base history : V) (zero : lh history = ∅) :
    step next base history = base := by
  rw [step, ite_eq_left zero]

theorem step_of_successor (next : V → V) (base history : V)
    (nonzero : lh history ≠ ∅) (successor : lh history = succ (⋃ˢ lh history)) :
    step next base history = next (znth history (⋃ˢ lh history)) := by
  rw [step, ite_eq_right nonzero, ite_eq_left successor]

theorem step_of_limit (next : V → V) (base history : V)
    (nonzero : lh history ≠ ∅) (limit : lh history ≠ succ (⋃ˢ lh history)) :
    step next base history = ⋃ˢ range history := by
  rw [step, ite_eq_right nonzero, ite_eq_right limit]

/-- Any reading of the supplied successor graph extends to a reading of the step graph. -/
theorem step_defines (next : V → V) {nextDef : SetTheorySemisentence 2}
    (defined : DefinedFunction (fun v : Fin 1 → V => next (v 0)) nextDef) :
    DefinedFunction (fun v : Fin 2 → V => step next (v 1) (v 0)) (stepDef nextDef) :=
  .mk fun v => by
    have empty : Defined (fun e : Fin 1 → V => e 0 = ∅) isEmpty := by
      refine .mk fun e => ?_
      simpa [isEmpty, FFL.FirstOrder.SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := e 0))
    have expanded :
        (stepDef nextDef).Evalb v ↔
          (lh (v 1) = ∅ ∧ v 0 = v 2) ∨
          (lh (v 1) ≠ ∅ ∧ lh (v 1) = succ (⋃ˢ lh (v 1)) ∧
            v 0 = next (znth (v 1) (⋃ˢ lh (v 1)))) ∨
          (lh (v 1) ≠ ∅ ∧ lh (v 1) ≠ succ (⋃ˢ lh (v 1)) ∧ v 0 = ⋃ˢ range (v 1)) := by
      simp [stepDef, empty.iff, lh.defined.iff, succ.defined.iff,
        sUnion.defined.iff, range.defined.iff, znth.defined.iff, defined.iff]
    rw [expanded]
    change _ ↔ v 0 = step next (v 2) (v 1)
    unfold step
    by_cases zero : lh (v 1) = ∅
    · rw [ite_eq_left zero]
      exact ⟨fun h => h.elim And.right (fun h => h.elim (fun p => (p.1 zero).elim) (fun p => (p.1 zero).elim)),
        fun result => .inl ⟨zero, result⟩⟩
    · rw [ite_eq_right zero]
      by_cases successor : lh (v 1) = succ (⋃ˢ lh (v 1))
      · rw [ite_eq_left successor]
        exact ⟨fun h => h.elim (fun p => (zero p.1).elim)
          (fun h => h.elim (fun p => p.2.2) (fun p => (p.2.1 successor).elim)),
          fun result => .inr (.inl ⟨zero, successor, result⟩)⟩
      · rw [ite_eq_right successor]
        exact ⟨fun h => h.elim (fun p => (zero p.1).elim)
          (fun h => h.elim (fun p => (successor p.2.1).elim) (fun p => p.2.2)),
          fun result => .inr (.inr ⟨zero, successor, result⟩)⟩


end OpenTuring.SetTheory.Recursion.UnionHierarchy
