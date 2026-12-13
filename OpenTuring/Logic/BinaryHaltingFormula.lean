module

public import OpenTuring.Logic.BinaryHistoryFormula
public import OpenTuring.Logic.BinaryHaltingFormula.Syntax

open OpenTuring.Logic.Membership

/-! Interpret blank-tape halting sentences. -/

@[expose] public section

namespace OpenTuring.Logic.Membership.UncheckedSetFormula

open OpenTuring.SetTheory.Arithmetic
open OpenTuring.Machine.Binary (Transition StateEncoding)

variable {Q : Type v} (states : List Q) (code : Q → Nat) (table : Transition Q)

private theorem mem_missingRows (covers : ∀ q, q ∈ states) (q : Q) (b : Bool) :
    (q, b) ∈ missingRows states table ↔ table q b = none := by
  cases b <;> simp [missingRows, covers]

theorem holds_blankStart (start : Nat) {V : Type u} {E : V → V → Prop}
    {d z : Nat} {c : Levels} {env : Nat → V} {default : V}
    (hz : z < d) (hc : inScope d c) :
    holds E (blankStart start z c) d env default ↔ BlankStart E start (env z) (levelValue env c) := by
  obtain ⟨hq, hl, hr⟩ := hc
  by_cases h : start = 0 <;>
    simp (disch := assumption) only [blankStart, BlankStart, h, ite_true, ite_false, allOf,
      holds_both, holds_eq, holds_numeral, holds_neg, holds_falsity, not_false_eq_true,
      and_true, levelValue]

theorem holds_missingRowFormula (covers : ∀ q, q ∈ states)
    {V : Type u} {E : V → V → Prop} {d : Nat} {c : Levels} {env : Nat → V} {default : V}
    (hc : inScope d c) :
    holds E (missingRowFormula states code table c) d env default ↔
      MissingBinaryRow E code table (levelValue env c) := by
  obtain ⟨hq, _, hr⟩ := hc
  rw [missingRowFormula, holds_anyOf_map]
  simp (disch := omega) only [Prod.exists, mem_missingRows states table covers, missingRow,
    holds_someSet, holds_both, holds_numeral, holds_bitCons, OpenTuring.Store.get_set, OpenTuring.Store.get_set_other,
    MissingBinaryRow, levelValue, ← exists_and_left]

theorem eval_binaryHalting (labels : StateEncoding Q) (table : Transition Q) (start : Q)
    {V : Type u} (E : V → V → Prop) (valuation : Nat → V) :
    eval E (binaryHalting labels table start) valuation ↔
      HaltingHistory E (BinaryStep E labels.code table)
        (BlankStart E (labels.code start)) (MissingBinaryRow E labels.code table) :=
  eval_binaryHistory labels.states labels.code table labels.covers (blankStart (labels.code start))
    (missingRowFormula labels.states labels.code table) (scope_blankStart (labels.code start))
    (scope_missingRowFormula labels.states labels.code table) E valuation _ _
    (holds_blankStart (labels.code start))
    (holds_missingRowFormula labels.states labels.code table labels.covers)

theorem eval_finBinaryHalting {n : Nat} (table : Transition (Fin n)) (start : Fin n)
    {V : Type u} (E : V → V → Prop) (valuation : Nat → V) :
    eval E (finBinaryHalting table start) valuation ↔
      HaltingHistory E (BinaryStep E Fin.val table)
        (BlankStart E start.val) (MissingBinaryRow E Fin.val table) :=
  eval_binaryHalting (.fin n) table start E valuation

end OpenTuring.Logic.Membership.UncheckedSetFormula

namespace OpenTuring.Logic.Membership
open OpenTuring.Machine.Binary OpenTuring.SetTheory.Arithmetic UncheckedSetFormula

theorem eval_binaryHaltingWith {Q : Type v} {V : Type u} {edge : HistoryEdge}
    {labels : StateEncoding Q} {table : Transition Q} {E : V → V → Prop}
    (reads : HistoryEdge.Reads edge labels table E) (start : Q) (valuation : Nat → V) :
    eval E (binaryHaltingSentenceWith edge labels table start).formula valuation ↔
      HaltingHistory E (BinaryStep E labels.code table)
        (BlankStart E (labels.code start)) (MissingBinaryRow E labels.code table) :=
  eval_binaryHistoryWith _ (HistoryEdge.scope edge) (blankStart (labels.code start))
    (missingRowFormula labels.states labels.code table) (scope_blankStart _)
    (scope_missingRowFormula _ _ _) E valuation _ (HistoryEdge.holds_erase reads) _ _
    (holds_blankStart _) (holds_missingRowFormula _ _ _ labels.covers)

/-- Changing row encodings preserves truth in every structure in which
both local step proofs hold, including structures with nonstandard time. -/
theorem binaryHaltingSentenceWith_congr {Q : Type v} {V : Type u} {first second : HistoryEdge}
    {labels : StateEncoding Q} {table : Transition Q} {E : V → V → Prop}
    (left : HistoryEdge.Reads first labels table E) (right : HistoryEdge.Reads second labels table E)
    (start : Q) (valuation : Nat → V) :
    eval E (binaryHaltingSentenceWith first labels table start).formula valuation ↔
      eval E (binaryHaltingSentenceWith second labels table start).formula valuation :=
  (eval_binaryHaltingWith left start valuation).trans (eval_binaryHaltingWith right start valuation).symm

end OpenTuring.Logic.Membership
