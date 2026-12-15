module

public import OpenTuring.SetTheory.BinaryObservation

open OpenTuring.Logic.Membership

/-! The generated blank-tape sentence agrees with binary execution in the
cumulative set hierarchy. -/

@[expose] public section

namespace OpenTuring.SetTheory.Standard

open OpenTuring.Logic.FirstOrder
open OpenTuring.Logic.Membership.UncheckedSetFormula
open OpenTuring.Machine.Binary
open OpenTuring.SetTheory.Arithmetic

variable {Q : Type*} (code : Q ↪ Nat) (table : Transition Q)

/-- A model-internal blank-tape history exists precisely when a finite
executable run reaches its undefined transition. -/
theorem blankHaltingHistory_iff_run (start : Q) :
    HaltingHistory memSet (BinaryStep memSet code table)
        (BlankStart memSet (code start)) (MissingBinaryRow memSet code table) ↔
      ∃ n z, OpenTuring.PartialRun.advance (Zipper.step table) (Zipper.blank start) n = some z ∧ table z.state z.head = none := by
  have endpoints :
      HaltingHistory memSet (BinaryStep memSet code table)
          (BlankStart memSet (code start)) (MissingBinaryRow memSet code table) ↔
        HaltingHistory memSet (BinaryStep memSet code table)
          (fun _ c => c = encodeZipper code (Zipper.blank start)) (MissingBinaryRow memSet code table) :=
    haltingHistory_congr memSet (fun _ c hz => blankStart_iff code start hz c) (fun _ => Iff.rfl)
  simpa only [missingBinaryRow_iff code table] using
    endpoints.trans (haltingHistory_iff_run code table (Zipper.blank start) (MissingBinaryRow memSet code table))

theorem eval_binaryHalting_iff_run (labels : StateEncoding Q) (table : Transition Q)
    (start : Q) (valuation : Nat → ZFSet.{0}) :
    eval memSet (binaryHalting labels table start) valuation ↔
      ∃ n z, OpenTuring.PartialRun.advance (Zipper.step table) (Zipper.blank start) n = some z ∧ table z.state z.head = none :=
  (eval_binaryHalting labels table start memSet valuation).trans
    (blankHaltingHistory_iff_run labels.embedding table start)

/-- The generated sentence is true iff execution from the blank tape
eventually has no configuration. -/
theorem eval_binaryHalting_iff_halts (labels : StateEncoding Q) (table : Transition Q)
    (start : Q) (valuation : Nat → ZFSet.{0}) :
    eval memSet (binaryHalting labels table start) valuation ↔
      ∃ n, OpenTuring.PartialRun.advance (Zipper.step table) (Zipper.blank start) n = none := by
  rw [eval_binaryHalting_iff_run labels table]
  constructor
  · rintro ⟨n, z, run, missing⟩
    exact ⟨n + 1, (OpenTuring.PartialRun.none_iff ..).mpr
      ⟨n, Nat.lt_succ_self n, z, run, Option.map_eq_none_iff.mpr missing⟩⟩
  · rintro ⟨n, halted⟩
    obtain ⟨m, _, z, run, missing⟩ := (OpenTuring.PartialRun.none_iff ..).mp halted
    exact ⟨m, z, run, Option.map_eq_none_iff.mp missing⟩

theorem eval_finBinaryHalting_iff_halts {n : Nat} (table : Transition (Fin n))
    (start : Fin n) (valuation : Nat → ZFSet.{0}) :
    eval memSet (finBinaryHalting table start) valuation ↔
      ∃ k, OpenTuring.PartialRun.advance (Zipper.step table) (Zipper.blank start) k = none :=
  eval_binaryHalting_iff_halts (.fin n) table start valuation

/-- The generated sentence is true iff the native binary execution stops. -/
theorem eval_binaryHalting_iff_execute (labels : StateEncoding Q) (table : Transition Q)
    (start : Q) (valuation : Nat → ZFSet.{0}) :
    eval memSet (binaryHalting labels table start) valuation ↔
      ∃ n, OpenTuring.PartialRun.advance (OpenTuring.Machine.Binary.step table) (Zipper.blank start).project n = none := by
  rw [eval_binaryHalting_iff_halts labels table]
  simp only [← Zipper.advance_project, Option.map_eq_none_iff]

theorem eval_finBinaryHalting_iff_execute {n : Nat} (table : Transition (Fin n))
    (start : Fin n) (valuation : Nat → ZFSet.{0}) :
    eval memSet (finBinaryHalting table start) valuation ↔
      ∃ k, OpenTuring.PartialRun.advance (OpenTuring.Machine.Binary.step table) (Zipper.blank start).project k = none :=
  eval_binaryHalting_iff_execute (.fin n) table start valuation

/-- A local row proof suffices for the same exact native halting contract. -/
theorem eval_binaryHaltingWith_iff_execute {edge : HistoryEdge} {labels : StateEncoding Q}
    {table : Transition Q} (rows : HistoryEdge.Reads edge labels table memSet)
    (start : Q) (valuation : Nat → ZFSet.{0}) :
    eval memSet (binaryHaltingSentenceWith edge labels table start).formula valuation ↔
      ∃ n, OpenTuring.PartialRun.advance (OpenTuring.Machine.Binary.step table) (Zipper.blank start).project n = none :=
  (binaryHaltingSentenceWith_iff_binaryHalting rows start valuation).trans
    (eval_binaryHalting_iff_execute labels table start valuation)

/-- Execution semantics for the default compact blank-tape sentence. -/
theorem eval_binaryHaltingSentence_iff_execute (labels : StateEncoding Q) (table : Transition Q)
    (start : Q) (valuation : Nat → ZFSet.{0}) :
    eval memSet (binaryHaltingSentence labels table start).formula valuation ↔
      ∃ n, OpenTuring.PartialRun.advance (OpenTuring.Machine.Binary.step table) (Zipper.blank start).project n = none :=
  eval_binaryHaltingWith_iff_execute (HistoryEdge.reads_flat labels table) start valuation

end OpenTuring.SetTheory.Standard
