module
import OpenTuring.Logic.FormulaSize
import OpenTuring.Logic.GroupedBinaryStep
import OpenTuring.SetTheory.BinaryObservation

open OpenTuring.Logic.Membership OpenTuring.Machine.Binary OpenTuring.SetTheory.Standard

namespace CompactHistoryCheck

-- Closed scoped evaluation has no hidden inhabitance requirement. In a nonempty
-- structure we can use any total assignment; otherwise the first ∃ is false.
example {V Q : Type*} (E : V → V → Prop) (labels : StateEncoding Q) (table : Transition Q)
    (start : Zipper Q) (q : Q) (left right : Nat) :
    (binaryObservationSentence labels table start
      (Observation.atConfiguration labels q left right)).eval E Fin.elim0 ↔
    (binaryObservationSentenceWith (HistoryEdge.grouped labels table) labels start
      (Observation.atConfiguration labels q left right)).eval E Fin.elim0 := by
  by_cases h : Nonempty V
  · obtain ⟨x⟩ := h
    rw [ScopedFormula.eval_iff_eval E _ Fin.elim0 (fun _ => x) (fun i => Fin.elim0 i),
        ScopedFormula.eval_iff_eval E _ Fin.elim0 (fun _ => x) (fun i => Fin.elim0 i)]
    exact binaryObservationSentenceWith_congr (HistoryEdge.reads_flat labels table)
      (HistoryEdge.reads_grouped labels table) start
      (Observation.reads_atConfiguration labels q left right) _
  · constructor <;> rintro ⟨x, _⟩ <;> exact False.elim (h ⟨x⟩)

private def encoding (n : Nat) : StateEncoding Bool where
  states := [true, false]
  covers q := by cases q <;> decide
  code q := if q then n + 1 else 0
  injective := by intro a b h; cases a <;> cases b <;> first | rfl | contradiction

private def labels := encoding (2^30 + 4)

private def table : Transition Bool
  | false, b => some ⟨b, .right, true⟩
  | true, _ => none

-- The left half starts with the nearest neighbor. The scanned bit belongs
-- to the right half. Removing far blanks or changing the origin has no effect.
private def start : Zipper Bool := ⟨false, -11, [false, true, true, false], true, [true, false, true, false]⟩
private def shifted : Zipper Bool := ⟨false, 9, [false, true, true], true, [true, false, true]⟩
private def goal : Observation := Observation.atConfiguration labels true 13 5

example : TapeEncoding.packHalf start.project.tape.left = 6 := rfl
example : TapeEncoding.packHalf start.project.tape.right₀ = 11 := rfl
example : (binaryObservationSentence labels table start goal).formula =
    (binaryObservationSentence labels table shifted goal).formula := rfl

-- A real one-step witness, not just an equivalence between two compilers.
example : (binaryObservationSentence labels table start goal).eval memSet Fin.elim0 := by
  rw [ScopedFormula.eval_iff_eval memSet _ Fin.elim0 (fun _ => natSet 0) (fun i => Fin.elim0 i),
      eval_binaryObservationSentence_iff_execute labels table start goal _ _
        (Observation.reads_atConfiguration labels true 13 5)]
  refine ⟨1, (⟨true, -10, [true, false, true, true, false], true, [false, true, false]⟩ :
    Zipper Bool).project, rfl, ?_, ?_, ?_⟩
  · exact (stateObservation_iff _ _ _).mpr rfl
  · exact numeral_natSet 13
  · exact numeral_natSet 5

-- Expanded trees, not shared object counts. The large code appears five
-- times: once at the start, twice as a destination and twice on missing rows.
-- At label one the legacy and guarded numerals both cost 18 nodes.
-- Grouping saves a zero source test but adds a dead state's large source test.
private def bigNodes := 18 + 30 * 11 + 2 * 14

example : (binaryHaltingSentence labels table true).formula.nodes =
    (binaryHaltingSentenceUnary (encoding 0) table true).formula.nodes + 5 * (bigNodes - 18) := by decide +kernel
example : (binaryHaltingSentenceWith (HistoryEdge.grouped labels table) labels table true).formula.nodes =
    (binaryHaltingSentence labels table true).formula.nodes + (bigNodes - 4) := by decide +kernel

-- Force a real 24-bit all-ones half tape through both the initial and final
-- builders. Blank stacks cost four nodes; a 24-bit all-ones numeral costs 593.
private def long : Zipper Bool := ⟨false, 0, [], true, List.replicate 23 true⟩
private def checkTape (z : Zipper Bool) (right : Nat) :=
  (binaryObservationSentence labels table z (Observation.atConfiguration labels true 0 right)).formula.nodes

example : TapeEncoding.packHalf long.project.tape.right₀ = 2^24 - 1 := rfl
example : checkTape long (2^24 - 1) =
    checkTape (Zipper.blank false) 0 + 2 * (593 - 4) := by decide +kernel

end CompactHistoryCheck
