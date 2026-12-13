module
public import OpenTuring.Logic.GroupedBinaryStep.Syntax
public import OpenTuring.Logic.BinaryHistoryFormula

open OpenTuring.Logic.Membership

/-! A table lookup that emits the source numeral once per state, outside its two
read branches. This is an alternative encoding of the same membership relation. -/
@[expose] public section
namespace OpenTuring.Logic.Membership.UncheckedSetFormula

open OpenTuring.Machine.Binary
open OpenTuring.SetTheory.Arithmetic
variable {Q : Type v}

theorem holds_groupedBinaryStep (states : List Q) (code : Q → Nat) (table : Transition Q)
    (covers : ∀ q, q ∈ states) {V : Type u} {E : V → V → Prop}
    {s t : Levels} {d : Nat} {env : Nat → V} {default : V}
    (hs : inScope d s) (ht : inScope d t) :
    holds E (groupedBinaryStep states code table s t) d env default ↔
      BinaryStep E code table (levelValue env s) (levelValue env t) := by
  have bits (read : Bool) : read ∈ [false, true] := by cases read <;> decide
  simp only [groupedBinaryStep, holds_anyOf_map, covers, true_and, holds_both,
    holds_numeral _ hs.1, bits, BinaryStep]
  apply exists_congr
  intro q
  rw [← exists_and_left]
  apply exists_congr
  intro read
  cases entry : table q read with
  | none => simp [holds_falsity]
  | some a =>
    rcases a with ⟨write, direction, next⟩
    cases direction <;> simp [holds_move _ _ _ _ hs ht, levelValue]

theorem eval_groupedBinaryHistory (states : List Q) (code : Q → Nat) (table : Transition Q)
    (covers : ∀ q, q ∈ states)
    (initial : Nat → Levels → UncheckedSetFormula) (terminal : Levels → UncheckedSetFormula)
    (initialScope : ∀ {d z c}, z < d → inScope d c → Scoped d (initial z c))
    (terminalScope : ∀ {d c}, inScope d c → Scoped d (terminal c))
    {V : Type u} (E : V → V → Prop) (valuation : Nat → V)
    (starts : V → OpenTuring.Logic.FirstOrder.Internal.Configuration V → Prop)
    (stops : OpenTuring.Logic.FirstOrder.Internal.Configuration V → Prop)
    (initialSemantics : ∀ {d z c env default}, z < d → inScope d c →
      (holds E (initial z c) d env default ↔ starts (env z) (levelValue env c)))
    (terminalSemantics : ∀ {d c env default}, inScope d c →
      (holds E (terminal c) d env default ↔ stops (levelValue env c))) :
    eval E (binaryHistoryWith (groupedBinaryStep states code table) initial terminal 0) valuation ↔
      HaltingHistory E (BinaryStep E code table) starts stops :=
  eval_binaryHistoryWith _ (scope_groupedBinaryStep states code table) _ _ initialScope terminalScope
    E valuation _ (holds_groupedBinaryStep states code table covers) starts stops initialSemantics terminalSemantics

end OpenTuring.Logic.Membership.UncheckedSetFormula

namespace OpenTuring.Logic.Membership.HistoryEdge
open OpenTuring.Machine.Binary UncheckedSetFormula

theorem reads_grouped {Q : Type v} {V : Type u} (labels : StateEncoding Q)
    (table : Transition Q) {E : V → V → Prop} : Reads (grouped labels table) labels table E :=
  fun ⦃_ _ _ _ _⦄ hs ht => holds_groupedBinaryStep _ _ _ labels.covers hs ht

end OpenTuring.Logic.Membership.HistoryEdge
