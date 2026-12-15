module
public import OpenTuring.Machine.Binary.StateEncoding.Embedding

public import OpenTuring.Logic.BinaryEndpoints
public import OpenTuring.SetTheory.StandardBinaryHistory

open OpenTuring.Logic.Membership

/-! Interpret finite starts and terminal observations in the standard
membership structure and compare them with native execution. -/

@[expose] public section

namespace OpenTuring.SetTheory.Standard

open OpenTuring.Logic.FirstOrder OpenTuring.Logic.Membership.UncheckedSetFormula
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.Machine.Binary

variable {Q : Type*}

theorem blankStart_iff (code : Q ↪ Nat) (start : Q) {zero : ZFSet.{0}} (hz : Empty memSet zero)
    (c : Internal.Configuration ZFSet.{0}) :
    BlankStart memSet (code start) zero c ↔ c = encodeZipper code (Zipper.blank start) := by
  obtain rfl := empty_eq hz
  rcases c with ⟨q, l, r⟩
  change ((if code start = 0 then q = natSet 0 else Numeral memSet (code start) q) ∧
    l = natSet 0 ∧ r = natSet 0) ↔
    (⟨q, l, r⟩ : Internal.Configuration ZFSet.{0}) = ⟨natSet (code start), natSet 0, natSet 0⟩
  have numeral_iff : Numeral memSet (code start) q ↔ q = natSet (code start) :=
    ⟨numeral_eq, fun h => h ▸ numeral_natSet (code start)⟩
  by_cases h : code start = 0 <;> simp [h, numeral_iff]

theorem zipperStart_iff (code : Q ↪ Nat) (start : Zipper Q) (c : Internal.Configuration ZFSet.{0}) :
    ZipperStart memSet code start c ↔ c = encodeZipper code start := by
  constructor
  · rcases c with ⟨q, l, r⟩
    rintro ⟨hq, hl, hr⟩
    rw [encodeZipper, encodeConfiguration, Internal.Configuration.mk.injEq]
    exact ⟨numeral_eq hq, numeral_eq hl, numeral_eq hr⟩
  · intro eq
    rw [eq]
    exact ⟨numeral_natSet _, numeral_natSet _, numeral_natSet _⟩

theorem stateObservation_iff (labels : StateEncoding Q) (state : Q) (c : Configuration Q) :
    StateObservation memSet labels.code state (encodeConfiguration labels.embedding c) ↔ c.state = state := by
  constructor
  · intro h
    exact labels.injective (natSet_injective (numeral_eq h))
  · intro h
    change Numeral memSet (labels.code state) (natSet (labels.code c.state))
    exact h.symm ▸ numeral_natSet _

theorem missingBinaryRow_iff (code : Q ↪ Nat) (table : Transition Q) (z : Zipper Q) :
    MissingBinaryRow memSet code table (encodeZipper code z) ↔ table z.state z.head = none := by
  change (∃ q b tail, table q b = none ∧ Numeral memSet (code q) (natSet (code z.state)) ∧
    BitCons memSet b tail (natSet (TapeEncoding.packHalf z.project.tape.right₀))) ↔ _
  constructor
  · rintro ⟨q, b, tail, ht, hq, hb⟩
    have eqState := code.injective (natSet_injective (numeral_eq hq))
    have eqBit : b = z.head :=
      (bitCons_packHalf_iff z.project.tape.right₀ b).mp ⟨tail, hb⟩
    exact eqState.symm ▸ eqBit ▸ ht
  · intro ht
    obtain ⟨tail, hb⟩ := (bitCons_packHalf_iff z.project.tape.right₀ z.head).mpr rfl
    exact ⟨z.state, z.head, tail, ht, numeral_natSet _, hb⟩

/-- Connect caller-supplied endpoint templates to a run from a specified zipper.
The interpretation of the initial template is only constrained at time zero. -/
theorem eval_binaryHistory_iff_run (encoding : StateEncoding Q) (table : Transition Q)
    (start : Zipper Q) (initial : Nat → Levels → UncheckedSetFormula) (terminal : Levels → UncheckedSetFormula)
    (initialScope : ∀ {d z c}, z < d → inScope d c → Scoped d (initial z c))
    (terminalScope : ∀ {d c}, inScope d c → Scoped d (terminal c))
    (valuation : Nat → ZFSet.{0})
    (starts : ZFSet.{0} → Internal.Configuration ZFSet.{0} → Prop)
    (stops : Internal.Configuration ZFSet.{0} → Prop)
    (initialSemantics : ∀ {d z c env default}, z < d → inScope d c →
      (holds memSet (initial z c) d env default ↔ starts (env z) (levelValue env c)))
    (terminalSemantics : ∀ {d c env default}, inScope d c →
      (holds memSet (terminal c) d env default ↔ stops (levelValue env c)))
    (atZero : ∀ z c, Empty memSet z → (starts z c ↔ c = encodeZipper encoding.embedding start)) :
    eval memSet (binaryHistory encoding.states encoding.embedding table initial terminal 0) valuation ↔
      ∃ n z, OpenTuring.PartialRun.advance (Zipper.step table) start n = some z ∧ stops (encodeZipper encoding.embedding z) :=
  (eval_binaryHistory encoding.states encoding.embedding table encoding.covers initial terminal
    initialScope terminalScope memSet valuation starts stops initialSemantics terminalSemantics).trans
    ((haltingHistory_congr memSet atZero (fun _ => Iff.rfl)).trans
      (haltingHistory_iff_run encoding.embedding table start stops))

theorem eval_binaryObservation_iff_run (encoding : StateEncoding Q) (table : Transition Q)
    (start : Zipper Q) (terminal : Levels → UncheckedSetFormula)
    (scope : ∀ {d c}, inScope d c → Scoped d (terminal c))
    (valuation : Nat → ZFSet.{0}) (stops : Internal.Configuration ZFSet.{0} → Prop)
    (semantics : ∀ {d c env default}, inScope d c →
      (holds memSet (terminal c) d env default ↔ stops (levelValue env c))) :
    eval memSet (binaryObservation encoding table start terminal) valuation ↔
      ∃ n z, OpenTuring.PartialRun.advance (Zipper.step table) start n = some z ∧ stops (encodeZipper encoding.embedding z) :=
  (eval_binaryObservation encoding table start terminal scope memSet valuation stops semantics).trans
    ((haltingHistory_congr memSet (fun _ c _ => zipperStart_iff encoding.embedding start c)
      (fun _ => Iff.rfl)).trans (haltingHistory_iff_run encoding.embedding table start stops))

theorem eval_binaryObservation_iff_execute (encoding : StateEncoding Q) (table : Transition Q)
    (start : Zipper Q) (terminal : Levels → UncheckedSetFormula)
    (scope : ∀ {d c}, inScope d c → Scoped d (terminal c))
    (valuation : Nat → ZFSet.{0}) (stops : Internal.Configuration ZFSet.{0} → Prop)
    (semantics : ∀ {d c env default}, inScope d c →
      (holds memSet (terminal c) d env default ↔ stops (levelValue env c))) :
    eval memSet (binaryObservation encoding table start terminal) valuation ↔
      ∃ n c, OpenTuring.PartialRun.advance (OpenTuring.Machine.Binary.step table) start.project n = some c ∧ stops (encodeConfiguration encoding.embedding c) := by
  rw [eval_binaryObservation_iff_run encoding table start terminal scope valuation stops semantics]
  constructor
  · rintro ⟨n, z, run, stop⟩
    refine ⟨n, z.project, ?_, stop⟩
    rw [← Zipper.advance_project, run]
    rfl
  · rintro ⟨n, c, run, stop⟩
    rw [← Zipper.advance_project] at run
    cases h : OpenTuring.PartialRun.advance (Zipper.step table) start n with
    | none => simp [h] at run
    | some z =>
      have eq : z.project = c := Option.some.inj (by simpa only [h, Option.map_some] using run)
      subst c
      exact ⟨n, z, h, stop⟩

theorem eval_observeState_iff_execute (encoding : StateEncoding Q) (table : Transition Q)
    (start : Zipper Q) (state : Q) (valuation : Nat → ZFSet.{0}) :
    eval memSet (binaryObservation encoding table start (observeState encoding.code state)) valuation ↔
      ∃ n c, OpenTuring.PartialRun.advance (OpenTuring.Machine.Binary.step table) start.project n = some c ∧ c.state = state := by
  rw [eval_binaryObservation_iff_execute encoding table start _
    (scope_observeState encoding.code state) valuation _ (holds_observeState encoding.code state)]
  simp only [stateObservation_iff encoding]

theorem eval_binaryObservation_missingRow_iff_run (encoding : StateEncoding Q) (table : Transition Q)
    (start : Zipper Q) (valuation : Nat → ZFSet.{0}) :
    eval memSet (binaryObservation encoding table start
        (missingRowFormula encoding.states encoding.embedding table)) valuation ↔
      ∃ n z, OpenTuring.PartialRun.advance (Zipper.step table) start n = some z ∧ table z.state z.head = none := by
  rw [eval_binaryObservation_iff_run encoding table start _
    (scope_missingRowFormula encoding.states encoding.embedding table) valuation _
    (holds_missingRowFormula encoding.states encoding.embedding table encoding.covers)]
  simp only [missingBinaryRow_iff encoding.embedding]

theorem eval_binaryObservation_missingRowCompact_iff_run (encoding : StateEncoding Q) (table : Transition Q)
    (start : Zipper Q) (valuation : Nat → ZFSet.{0}) :
    eval memSet (binaryObservation encoding table start
        (missingRowFormulaCompact encoding.states encoding.embedding table)) valuation ↔
      ∃ n z, OpenTuring.PartialRun.advance (Zipper.step table) start n = some z ∧ table z.state z.head = none := by
  rw [eval_binaryObservation_iff_run encoding table start _
    (scope_missingRowFormulaCompact encoding.states encoding.embedding table) valuation _
    (holds_missingRowFormulaCompact encoding.states encoding.embedding table encoding.covers)]
  simp only [missingBinaryRow_iff encoding.embedding]

end OpenTuring.SetTheory.Standard

namespace OpenTuring.SetTheory.Standard
open OpenTuring.Machine.Binary OpenTuring.Logic.FirstOrder

/-- A checked endpoint can observe a running configuration, including the start. -/
theorem eval_binaryObservationSentence_iff_execute {Q : Type*} (encoding : StateEncoding Q)
    (table : Transition Q) (start : Zipper Q) (test : Observation) (valuation : Nat → ZFSet.{0})
    (stops : Internal.Configuration ZFSet.{0} → Prop) (reads : Observation.Reads test memSet stops) :
    eval memSet (binaryObservationSentence encoding table start test).formula valuation ↔
      ∃ n c, OpenTuring.PartialRun.advance (OpenTuring.Machine.Binary.step table) start.project n = some c ∧
        stops (encodeConfiguration encoding.embedding c) :=
  eval_binaryObservation_iff_execute encoding table start _ (Observation.scope test) valuation stops
    (Observation.holds_erase reads)

theorem eval_binaryObservationWith_iff_execute {Q : Type*} {edge : HistoryEdge}
    {labels : StateEncoding Q} {table : Transition Q} (rows : HistoryEdge.Reads edge labels table memSet)
    (start : Zipper Q) {test : Observation} {stops : Internal.Configuration ZFSet.{0} → Prop}
    (reads : Observation.Reads test memSet stops) (valuation : Nat → ZFSet.{0}) :
    eval memSet (binaryObservationSentenceWith edge labels start test).formula valuation ↔
      ∃ n c, OpenTuring.PartialRun.advance (OpenTuring.Machine.Binary.step table) start.project n = some c ∧
        stops (encodeConfiguration labels.embedding c) :=
  (binaryObservationSentenceWith_congr rows (HistoryEdge.reads_flat labels table) start reads valuation).trans
    (eval_binaryObservationSentence_iff_execute labels table start test valuation stops reads)

end OpenTuring.SetTheory.Standard
