module

public import OpenTuring.Logic.BinaryHistoryFormula.Scoped
public import OpenTuring.Machine.Binary.StateEncoding

open OpenTuring.Logic.Membership

/-! Generate a closed membership sentence for halting from a blank tape. -/

@[expose] public section

namespace OpenTuring.Logic.Membership.UncheckedSetFormula

open OpenTuring.Machine.Binary (Transition StateEncoding)

variable {Q : Type v} (states : List Q) (code : Q → Nat) (table : Transition Q)

/-- The initial stacks are the time-zero object. A zero start code uses that object directly. -/
def blankStart (start z : Nat) (c : Levels) : UncheckedSetFormula :=
  allOf [if start = 0 then eq c.state z else numeral start c.state,
    eq c.left z, eq c.right z]

/-- Enumerate undefined entries in state order, with false before true. -/
def missingRows : List (Q × Bool) :=
  (states.flatMap fun q => [false, true].map fun b => (q, b)).filter fun (q, b) =>
    (table q b).isNone

def missingRow (c : Levels) (arm : Q × Bool) : UncheckedSetFormula :=
  someSet fun tail => both (numeral (code arm.1) c.state) (bitCons arm.2 tail c.right)

/-- Disjoin the state and scanned-symbol tests for undefined entries. -/
def missingRowFormula (c : Levels) : UncheckedSetFormula :=
  anyOf ((missingRows states table).map (missingRow code c))

theorem scope_blankStart (start : Nat) {d z : Nat} {c : Levels}
    (hz : z < d) (hc : inScope d c) : Scoped d (blankStart start z c) := by
  obtain ⟨hq, hl, hr⟩ := hc
  by_cases h : start = 0 <;>
    simp (disch := assumption) only [blankStart, h, ite_true, ite_false, allOf, scope_both,
      scope_eq, scope_numeral, scope_neg, scope_falsity, and_true]

theorem scope_missingRowFormula {d : Nat} {c : Levels} (hc : inScope d c) :
    Scoped d (missingRowFormula states code table c) := by
  obtain ⟨hq, _, hr⟩ := hc
  simp only [missingRowFormula, scope_anyOf, List.forall_mem_map]
  intro arm _
  simp (disch := omega) only [missingRow, scope_someSet, scope_both, scope_numeral,
    scope_bitCons, and_self]

/-- As in `blankStart`, share the time-zero object when the label is zero. -/
def blankStartCompact (start z : Nat) (c : Levels) : UncheckedSetFormula :=
  allOf [if start = 0 then eq c.state z else compactNumeral start c.state,
    eq c.left z, eq c.right z]

def missingRowCompact (c : Levels) (arm : Q × Bool) : UncheckedSetFormula :=
  someSet fun tail => both (compactNumeral (code arm.1) c.state) (bitCons arm.2 tail c.right)

/-- Disjoin the state and scanned-symbol tests for undefined entries. -/
def missingRowFormulaCompact (c : Levels) : UncheckedSetFormula :=
  anyOf ((missingRows states table).map (missingRowCompact code c))

theorem scope_blankStartCompact (start : Nat) {d z : Nat} {c : Levels}
    (hz : z < d) (hc : inScope d c) : Scoped d (blankStartCompact start z c) := by
  obtain ⟨hq, hl, hr⟩ := hc
  by_cases h : start = 0 <;>
    simp (disch := assumption) only [blankStartCompact, h, ite_true, ite_false, allOf, scope_both,
      scope_eq, scope_compactNumeral, scope_neg, scope_falsity, and_true]

theorem scope_missingRowFormulaCompact {d : Nat} {c : Levels} (hc : inScope d c) :
    Scoped d (missingRowFormulaCompact states code table c) := by
  obtain ⟨hq, _, hr⟩ := hc
  simp only [missingRowFormulaCompact, scope_anyOf, List.forall_mem_map]
  intro arm _
  simp (disch := omega) only [missingRowCompact, scope_someSet, scope_both, scope_compactNumeral,
    scope_bitCons, and_self]

/-- Compile the start label and partial table. Only undefined rows contribute
disjuncts to the terminal predicate. -/
def binaryHalting (labels : StateEncoding Q) (table : Transition Q) (start : Q) : Formula :=
  binaryHistory labels.states labels.code table (blankStart (labels.code start))
    (missingRowFormula labels.states labels.code table) 0

theorem binaryHalting_closed (labels : StateEncoding Q) (table : Transition Q) (start : Q) :
    Closed (binaryHalting labels table start) :=
  binaryHistory_closed labels.states labels.code table _ _
    (scope_blankStart (labels.code start)) (scope_missingRowFormula labels.states labels.code table)

/-- Use guarded doubling for every state label: start, source, destination and missing rows. -/
def binaryHaltingCompact (labels : StateEncoding Q) (table : Transition Q) (start : Q) : Formula :=
  binaryHistoryCompact labels.states labels.code table (blankStartCompact (labels.code start))
    (missingRowFormulaCompact labels.states labels.code table) 0

theorem binaryHaltingCompact_closed (labels : StateEncoding Q) (table : Transition Q) (start : Q) :
    Closed (binaryHaltingCompact labels table start) :=
  binaryHistoryCompact_closed labels.states labels.code table _ _
    (scope_blankStartCompact (labels.code start)) (scope_missingRowFormulaCompact labels.states labels.code table)

def finBinaryHalting {n : Nat} (table : Transition (Fin n)) (start : Fin n) : Formula :=
  binaryHalting (.fin n) table start

theorem finBinaryHalting_closed {n : Nat} (table : Transition (Fin n)) (start : Fin n) :
    Closed (finBinaryHalting table start) :=
  binaryHalting_closed (.fin n) table start

end OpenTuring.Logic.Membership.UncheckedSetFormula

namespace OpenTuring.Logic.Membership
open OpenTuring.Machine.Binary

open UncheckedSetFormula

/-- Choose a checked step formula for a blank-tape history. -/
def binaryHaltingSentenceWith {Q : Type v} (edge : HistoryEdge) (labels : StateEncoding Q)
    (table : Transition Q) (start : Q) : Sentence :=
  ScopedFormula.history edge
    (fun z c => ⟨blankStartCompact (labels.code start) z.val c.raw _,
      scope_blankStartCompact _ z.isLt c.scope⟩)
    (fun c => ⟨missingRowFormulaCompact labels.states labels.code table c.raw _,
      scope_missingRowFormulaCompact _ _ _ c.scope⟩)

/-- Start with two empty tape stacks and stop at an undefined row. -/
def binaryHaltingSentence {Q : Type v} (labels : StateEncoding Q) (table : Transition Q)
    (start : Q) : Sentence :=
  binaryHaltingSentenceWith (HistoryEdge.flat labels table) labels table start

theorem binaryHaltingSentence_formula {Q : Type v} (labels : StateEncoding Q)
    (table : Transition Q) (start : Q) :
    (binaryHaltingSentence labels table start).formula = binaryHaltingCompact labels table start := rfl

/-- Explicit compatibility entry point for the historical unary blank-tape sentence. -/
def binaryHaltingSentenceUnary {Q : Type v} (labels : StateEncoding Q) (table : Transition Q)
    (start : Q) : Sentence :=
  ⟨binaryHalting labels table start, binaryHalting_closed labels table start⟩

theorem binaryHaltingSentenceUnary_formula {Q : Type v} (labels : StateEncoding Q)
    (table : Transition Q) (start : Q) :
    (binaryHaltingSentenceUnary labels table start).formula = binaryHalting labels table start := rfl

end OpenTuring.Logic.Membership
