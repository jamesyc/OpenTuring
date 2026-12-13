module
public import I3_276.Proof.PackedCalculus
public import I3_276.Calculus.Relabel
@[expose] public section

open OpenTuring.Theory.I3

open OpenTuring

open OpenTuring.Rewriting

namespace I3_276.PackedCaptures

open OpenTuring.Calculus.RelationEquations.Guarded
open OpenTuring.Calculus.RelationEquations.Guarded.Templates
open Calculus (term pattern term_twice)

/-- Ground closure under the relabeled templates. Every use of every equation
takes all its captures from one packed word through the optimized reader. -/
abbrev PackedDerives := Dictionary.ProvesFrom Calculus.relabeledEquations fields

theorem PackedDerives.row {e : Equation} (he : e ∈ equations) (w : Nat) :
    PackedDerives ((pattern e.1).instantiate (fields w)) ((pattern e.2).instantiate (fields w)) :=
  Dictionary.ProvesFrom.row (fields := fields)
    (List.mem_map_of_mem (f := Relabel.equation Calculus.tag) he) w

/-- Relabeling the physical dictionary recovers the reference ground calculus. -/
theorem packed_derives_iff (s t : RawTerm) :
    PackedDerives s t ↔ OpenTuring.Equational.Derives (term s) (term t) := by
  let translated := fun w => term ∘ fields w
  have cover := fields_coverage.map_involutive term term_twice (fun t => (Calculus.guarded_iff t).mpr)
  have relabel := Dictionary.relabel_iff Calculus.permutation equations translated (term s) (term t)
  change Dictionary.ProvesFrom Calculus.relabeledEquations (fun w => term ∘ translated w)
    (term (term s)) (term (term t)) ↔ Dictionary.Proves translated (term s) (term t) at relabel
  have back (w : Nat) : term ∘ translated w = fields w := funext fun i => term_twice _
  exact (by simpa only [term_twice, back] using relabel :
    PackedDerives s t ↔ Dictionary.Proves translated (term s) (term t)).trans
    (Dictionary.proves_iff_derives cover _ _)

/-- External consistency calibration for the optimized mathematical calculus. -/
theorem packed_underivability_iff_consistency :
    (¬ PackedDerives (.app 1 []) (.app 0 [])) ↔ OpenTuring.Theory.I3.ZFCI3Consistent := by
  rw [packed_derives_iff]
  simpa [Calculus.tag] using OpenTuring.Equational.guarded_underivability_iff_consistency

end I3_276.PackedCaptures
