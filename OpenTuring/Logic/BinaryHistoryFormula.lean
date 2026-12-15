module
public import OpenTuring.Logic.BinaryHistoryFormula.Scoped
public import OpenTuring.SetTheory.BinaryHistory

open OpenTuring.Logic.Membership

/-! Interpretation of binary history formulas in a membership structure. -/
@[expose] public section

namespace OpenTuring.Logic.Membership.UncheckedSetFormula

open OpenTuring.SetTheory.Arithmetic
open OpenTuring.Machine.Binary (Transition)

theorem holds_successfulRow (source : Nat) (read write right : Bool) (next : Nat)
    {V : Type u} {E : V → V → Prop} {s t : Levels} {d : Nat} {env : Nat → V} {default : V}
    (hs : inScope d s) (ht : inScope d t) :
    holds E (successfulRow source read write right next s t) d env default ↔
      Numeral E source (levelValue env s).state ∧
        OpenTuring.Logic.FirstOrder.Internal.Move E read write right next (levelValue env s) (levelValue env t) := by
  simp only [successfulRow, holds_both, holds_numeral _ hs.1, holds_move _ _ _ _ hs ht, levelValue]

theorem holds_successfulRowCompact (source : Nat) (read write right : Bool) (next : Nat)
    {V : Type u} {E : V → V → Prop} {s t : Levels} {d : Nat} {env : Nat → V} {default : V}
    (hs : inScope d s) (ht : inScope d t) :
    holds E (successfulRowCompact source read write right next s t) d env default ↔
      Numeral E source (levelValue env s).state ∧
        OpenTuring.Logic.FirstOrder.Internal.Move E read write right next (levelValue env s) (levelValue env t) := by
  simp only [successfulRowCompact, holds_both, holds_compactNumeral _ hs.1, holds_moveCompact _ _ _ _ hs ht, levelValue]

variable {Q : Type v} (states : List Q) (code : Q → Nat) (table : Transition Q)

theorem holds_binaryStep (covers : ∀ q, q ∈ states) {V : Type u} {E : V → V → Prop}
    {s t : Levels} {d : Nat} {env : Nat → V} {default : V}
    (hs : inScope d s) (ht : inScope d t) :
    holds E (binaryStep states code table s t) d env default ↔
      BinaryStep E code table (levelValue env s) (levelValue env t) := by
  have bits (read : Bool) : read ∈ [false, true] := by cases read <;> decide
  simp only [binaryStep, holds_anyOf_map, covers, bits, true_and, BinaryStep]
  apply exists_congr
  intro q
  apply exists_congr
  intro read
  cases entry : table q read with
  | none => simp [holds_falsity]
  | some a =>
    rcases a with ⟨write, direction, next⟩
    cases direction <;> simp [holds_successfulRow _ _ _ _ _ hs ht]

theorem holds_binaryStepCompact (covers : ∀ q, q ∈ states) {V : Type u} {E : V → V → Prop}
    {s t : Levels} {d : Nat} {env : Nat → V} {default : V}
    (hs : inScope d s) (ht : inScope d t) :
    holds E (binaryStepCompact states code table s t) d env default ↔
      BinaryStep E code table (levelValue env s) (levelValue env t) := by
  refine Iff.trans ?_ (holds_binaryStep (default := default) states code table covers hs ht)
  simp only [binaryStepCompact, binaryStep, holds_anyOf_map]
  apply exists_congr
  intro q
  apply and_congr_right
  intro _
  apply exists_congr
  intro read
  apply and_congr_right
  intro _
  cases table q read <;>
    simp only [holds_successfulRowCompact _ _ _ _ _ hs ht, holds_successfulRow _ _ _ _ _ hs ht]

theorem eval_binaryHistoryWith (edge : Levels → Levels → UncheckedSetFormula)
    (edgeScope : ∀ {s t d}, inScope d s → inScope d t → Scoped d (edge s t))
    (initial : Nat → Levels → UncheckedSetFormula) (terminal : Levels → UncheckedSetFormula)
    (initialScope : ∀ {d z c}, z < d → inScope d c → Scoped d (initial z c))
    (terminalScope : ∀ {d c}, inScope d c → Scoped d (terminal c))
    {V : Type u} (E : V → V → Prop) (valuation : Nat → V)
    (relation : OpenTuring.Logic.FirstOrder.Internal.Configuration V → OpenTuring.Logic.FirstOrder.Internal.Configuration V → Prop)
    (edgeSemantics : ∀ {s t d env default}, inScope d s → inScope d t →
      (holds E (edge s t) d env default ↔ relation (levelValue env s) (levelValue env t)))
    (starts : V → OpenTuring.Logic.FirstOrder.Internal.Configuration V → Prop)
    (stops : OpenTuring.Logic.FirstOrder.Internal.Configuration V → Prop)
    (initialSemantics : ∀ {d z c env default}, z < d → inScope d c →
      (holds E (initial z c) d env default ↔ starts (env z) (levelValue env c)))
    (terminalSemantics : ∀ {d c env default}, inScope d c →
      (holds E (terminal c) d env default ↔ stops (levelValue env c))) :
    eval E (binaryHistoryWith edge initial terminal 0) valuation ↔
      HaltingHistory E relation starts stops := by
  rw [eval_levels (default := valuation 0) _
    (binaryHistoryWith_closed edge edgeScope initial terminal initialScope terminalScope)]
  simp (disch := first | decide | (unfold inScope; decide)) only [binaryHistoryWith, atConfiguration, someConfig, allOf,
    holds_someSet, holds_both, holds_eachIn, holds_natObject, holds_successor, holds_empty,
    holds_functionOn, holds_graphValue, holds_neg, holds_falsity, not_false_eq_true, and_true,
    edgeSemantics, initialSemantics, terminalSemantics,
    levelValue, OpenTuring.Store.get_set, OpenTuring.Store.get_set_other, HaltingHistory, EdgeAt, ← exists_and_left]

theorem eval_binaryHistory (covers : ∀ q, q ∈ states)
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
    eval E (binaryHistory states code table initial terminal 0) valuation ↔
      HaltingHistory E (BinaryStep E code table) starts stops :=
  eval_binaryHistoryWith _ (scope_binaryStep states code table) _ _ initialScope terminalScope
    E valuation _ (holds_binaryStep states code table covers) starts stops initialSemantics terminalSemantics

theorem eval_binaryHistoryCompact (covers : ∀ q, q ∈ states)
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
    eval E (binaryHistoryCompact states code table initial terminal 0) valuation ↔
      HaltingHistory E (BinaryStep E code table) starts stops :=
  eval_binaryHistoryWith _ (scope_binaryStepCompact states code table) _ _ initialScope terminalScope
    E valuation _ (holds_binaryStepCompact states code table covers) starts stops initialSemantics terminalSemantics

end OpenTuring.Logic.Membership.UncheckedSetFormula

namespace OpenTuring.Logic.Membership.HistoryEdge
open OpenTuring.Machine.Binary OpenTuring.SetTheory.Arithmetic UncheckedSetFormula

/-- Local correctness at arbitrary binder depths, independently of endpoints. -/
def Reads {Q : Type v} {V : Type u} (edge : HistoryEdge) (labels : StateEncoding Q)
    (table : Transition Q) (E : V → V → Prop) : Prop :=
  ∀ ⦃s t d env default⦄, (hs : inScope d s) → (ht : inScope d t) →
    (eval E (edge (Coordinates.ofLevels s hs) (Coordinates.ofLevels t ht)).formula
      (assignment d env default) ↔ BinaryStep E labels.code table (levelValue env s) (levelValue env t))

theorem reads_flatUnary {Q : Type v} {V : Type u} (labels : StateEncoding Q)
    (table : Transition Q) {E : V → V → Prop} : Reads (flatUnary labels table) labels table E :=
  fun ⦃_ _ _ _ _⦄ hs ht => holds_binaryStep _ _ _ labels.covers hs ht

theorem reads_flat {Q : Type v} {V : Type u} (labels : StateEncoding Q)
    (table : Transition Q) {E : V → V → Prop} : Reads (flat labels table) labels table E :=
  fun ⦃_ _ _ _ _⦄ hs ht => holds_binaryStepCompact _ _ _ labels.covers hs ht

/-- Only the bridge to raw history semantics needs out-of-scope behavior. -/
def erase (edge : HistoryEdge) (s t : Levels) : UncheckedSetFormula := fun d =>
  if hs : s.state < d ∧ s.left < d ∧ s.right < d then
    if ht : t.state < d ∧ t.left < d ∧ t.right < d then
      (edge (Coordinates.ofLevels s hs) (Coordinates.ofLevels t ht)).formula
    else .bot
  else .bot

theorem scope (edge : HistoryEdge) {s t d} (hs : inScope d s) (ht : inScope d t) :
    Scoped d (erase edge s t) := by
  unfold Scoped erase
  unfold inScope at hs ht
  rw [dite_eq_left hs, dite_eq_left ht]
  exact (edge (Coordinates.ofLevels s hs) (Coordinates.ofLevels t ht)).bound

theorem holds_erase {Q : Type v} {V : Type u} {edge : HistoryEdge} {labels : StateEncoding Q}
    {table : Transition Q} {E : V → V → Prop} (reads : Reads edge labels table E)
    {s t d env default} (hs : inScope d s) (ht : inScope d t) :
    holds E (erase edge s t) d env default ↔
      BinaryStep E labels.code table (levelValue env s) (levelValue env t) := by
  unfold holds erase
  unfold inScope at hs ht
  rw [dite_eq_left hs, dite_eq_left ht]
  exact reads hs ht

end OpenTuring.Logic.Membership.HistoryEdge
