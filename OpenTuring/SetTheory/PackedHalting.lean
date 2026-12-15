module
public import OpenTuring.Machine.Packed.SymbolicExecution

public import OpenTuring.Logic.PackedHaltingFormula
public import OpenTuring.Machine.Packed
public import OpenTuring.Machine.Simulation
public import OpenTuring.SetTheory.BinaryHalting

open OpenTuring.Logic.Membership

/-! Interpret the packed-machine halting sentence in the standard set hierarchy. -/

@[expose] public section

namespace OpenTuring.Logic.Membership.UncheckedSetFormula
open OpenTuring.Machine.Packed

/-- The two packed encodings have the same meaning even for nonstandard
histories. No assumption on the membership structure is needed. -/
theorem eval_packedHaltingCompact_iff_packedHalting {format : RowFormat}
    (m : Machine format) (start : Nat) {V : Type u} (E : V → V → Prop) (valuation : Nat → V) :
    eval E (packedHaltingCompact m start) valuation ↔ eval E (packedHalting m start) valuation :=
  (eval_binaryHaltingCompact (stateEncoding m start) (symbolicTable m start)
    (startLabel m start) E valuation).trans (eval_binaryHalting _ _ _ E valuation).symm

end OpenTuring.Logic.Membership.UncheckedSetFormula

namespace OpenTuring.SetTheory.Standard

open OpenTuring.Logic.FirstOrder
open OpenTuring.Logic.Membership.UncheckedSetFormula
open OpenTuring.Machine
open OpenTuring.Machine.Packed

variable {format : RowFormat}

/-- The generated sentence and the packed run agree on eventual absence. -/
theorem eval_packedHalting_iff_run_none (m : Machine format) (start : Nat)
    (valuation : Nat → ZFSet.{0}) :
    eval memSet (packedHalting m start) valuation ↔
      ∃ n, OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step m) ⟨start, 0, 0⟩ n = none := by
  rw [packedHalting, eval_binaryHalting_iff_execute]
  let c := (Binary.Zipper.blank (startLabel m start)).project
  change (∃ n, OpenTuring.PartialRun.advance (Binary.step (symbolicTable m start)) c n = none) ↔ _
  have startPacked : Correspondence.packConfiguration (forgetLabel c) = ⟨start, 0, 0⟩ := rfl
  simp only [← startPacked, ← run_symbolicTable m start c, Option.map_eq_none_iff]

theorem eval_packedHalting_iff_halts (m : Machine format) (start : Nat)
    (valuation : Nat → ZFSet.{0}) :
    eval memSet (packedHalting m start) valuation ↔ OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step m) ⟨start, 0, 0⟩ := by
  rw [eval_packedHalting_iff_run_none]
  exact
    (OpenTuring.PartialRun.halts_iff_exists_none (next := step m) (start := ⟨start, 0, 0⟩)).symm

theorem eval_packedBlankHalting_iff_run (m : Machine format) (valuation : Nat → ZFSet.{0}) :
    eval memSet (packedBlankHalting m) valuation ↔ ∃ n, OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step m) blank n = none :=
  eval_packedHalting_iff_run_none m 0 valuation

theorem eval_packedHaltingCompact_iff_run_none (m : Machine format) (start : Nat)
    (valuation : Nat → ZFSet.{0}) :
    eval memSet (packedHaltingCompact m start) valuation ↔
      ∃ n, OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step m) ⟨start, 0, 0⟩ n = none :=
  (eval_packedHaltingCompact_iff_packedHalting m start memSet valuation).trans
    (eval_packedHalting_iff_run_none m start valuation)

theorem eval_packedHaltingCompact_iff_halts (m : Machine format) (start : Nat)
    (valuation : Nat → ZFSet.{0}) :
    eval memSet (packedHaltingCompact m start) valuation ↔
      OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step m) ⟨start, 0, 0⟩ :=
  (eval_packedHaltingCompact_iff_packedHalting m start memSet valuation).trans
    (eval_packedHalting_iff_halts m start valuation)

theorem eval_packedBlankHaltingCompact_iff_run (m : Machine format) (valuation : Nat → ZFSet.{0}) :
    eval memSet (packedBlankHaltingCompact m) valuation ↔
      ∃ n, OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step m) blank n = none :=
  eval_packedHaltingCompact_iff_run_none m 0 valuation

end OpenTuring.SetTheory.Standard
