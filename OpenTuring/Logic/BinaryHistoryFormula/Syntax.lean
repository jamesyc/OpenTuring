module

public import OpenTuring.Logic.TapeFormulas
public import OpenTuring.Machine.Binary.Transition
public import Init.Data.List.FinRange

open OpenTuring.Logic.Membership

/-! A finite partial table and two membership predicates compile to a closed
sentence about model-internal time and tape stacks. -/

@[expose] public section

namespace OpenTuring.Logic.Membership.UncheckedSetFormula

open OpenTuring.Machine.Binary (Transition)

/-- A successful row tests its source state and scanned bit, then performs
its write and move. The destination code may be outside the source states. -/
def successfulRow (source : Nat) (read write right : Bool) (next : Nat)
    (s t : Levels) : UncheckedSetFormula :=
  both (numeral source s.state) (move read write right next s t)

theorem scope_successfulRow (source : Nat) (read write right : Bool) (next : Nat)
    {s t : Levels} {d : Nat} (hs : inScope d s) (ht : inScope d t) :
    Scoped d (successfulRow source read write right next s t) :=
  (scope_both _ _ _).mpr ⟨scope_numeral _ hs.1, scope_move _ _ _ _ hs ht⟩

/-- Both occurrences of a state label use the compact numeral compiler. -/
def successfulRowCompact (source : Nat) (read write right : Bool) (next : Nat)
    (s t : Levels) : UncheckedSetFormula :=
  both (compactNumeral source s.state) (moveCompact read write right next s t)

theorem scope_successfulRowCompact (source : Nat) (read write right : Bool) (next : Nat)
    {s t : Levels} {d : Nat} (hs : inScope d s) (ht : inScope d t) :
    Scoped d (successfulRowCompact source read write right next s t) :=
  (scope_both _ _ _).mpr ⟨scope_compactNumeral _ hs.1, scope_moveCompact _ _ _ _ hs ht⟩

variable {Q : Type v} (states : List Q) (code : Q → Nat) (table : Transition Q)

/-- List transitions in input enumeration order, with false before true. An
undefined table entry contributes falsity to the disjunction. -/
def binaryStep (s t : Levels) : UncheckedSetFormula :=
  anyOf (states.map fun q => anyOf ([false, true].map fun read =>
    match table q read with
    | none => falsity
    | some a => successfulRow (code q) read a.write
        (match a.direction with | .right => true | .left => false) (code a.next) s t))

theorem scope_binaryStep {s t : Levels} {d : Nat} (hs : inScope d s) (ht : inScope d t) :
    Scoped d (binaryStep states code table s t) := by
  simp only [binaryStep, scope_anyOf, List.forall_mem_map]
  intro q _ read _
  cases table q read with
  | none => exact scope_falsity d
  | some a => exact scope_successfulRow _ _ _ _ _ hs ht

/-- The same ordered disjunction as `binaryStep`, with compact source and destination. -/
def binaryStepCompact (s t : Levels) : UncheckedSetFormula :=
  anyOf (states.map fun q => anyOf ([false, true].map fun read =>
    match table q read with
    | none => falsity
    | some a => successfulRowCompact (code q) read a.write
        (match a.direction with | .right => true | .left => false) (code a.next) s t))

theorem scope_binaryStepCompact {s t : Levels} {d : Nat} (hs : inScope d s) (ht : inScope d t) :
    Scoped d (binaryStepCompact states code table s t) := by
  simp only [binaryStepCompact, scope_anyOf, List.forall_mem_map]
  intro q _ read _
  cases table q read with
  | none => exact scope_falsity d
  | some a => exact scope_successfulRowCompact _ _ _ _ _ hs ht

/-- Read all three configuration coordinates at one time in the history. -/
def atConfiguration (graphs : Levels) (time : Nat) (body : Levels → UncheckedSetFormula) : UncheckedSetFormula :=
  someConfig fun c => allOf [graphValue graphs.state time c.state,
    graphValue graphs.left time c.left, graphValue graphs.right time c.right, body c]

/-- There are graph values for the initial configuration at zero, an edge
between each time and its successor up to the last time, and a terminal
configuration at the last time. The initial template also receives zero. -/
def binaryHistoryWith (edge : Levels → Levels → UncheckedSetFormula)
    (initial : Nat → Levels → UncheckedSetFormula) (terminal : Levels → UncheckedSetFormula) :
    UncheckedSetFormula :=
  someSet fun k => someSet fun dom => someSet fun z => someConfig fun graphs =>
    allOf [natObject k, successor k dom, empty z,
      functionOn graphs.state dom, functionOn graphs.left dom, functionOn graphs.right dom,
      atConfiguration graphs z (initial z),
      eachIn k fun i => someSet fun j => both (successor i j)
        (atConfiguration graphs i fun s =>
          atConfiguration graphs j fun t => edge s t),
      atConfiguration graphs k terminal]

theorem binaryHistoryWith_closed (edge : Levels → Levels → UncheckedSetFormula)
    (edgeScope : ∀ {s t d}, inScope d s → inScope d t → Scoped d (edge s t))
    (initial : Nat → Levels → UncheckedSetFormula) (terminal : Levels → UncheckedSetFormula)
    (initialScope : ∀ {d z c}, z < d → inScope d c → Scoped d (initial z c))
    (terminalScope : ∀ {d c}, inScope d c → Scoped d (terminal c)) :
    Closed (binaryHistoryWith edge initial terminal 0) := by
  change Scoped 0 (binaryHistoryWith edge initial terminal)
  simp (disch := first | decide | (unfold inScope; decide)) only [binaryHistoryWith, atConfiguration, someConfig, allOf,
    scope_someSet, scope_both, scope_eachIn, scope_natObject, scope_successor, scope_empty,
    scope_functionOn, scope_graphValue, scope_neg, scope_falsity, initialScope,
    terminalScope, edgeScope, and_self]

/-- The standard flat list of successful rows. -/
def binaryHistory (initial : Nat → Levels → UncheckedSetFormula) (terminal : Levels → UncheckedSetFormula) :
    UncheckedSetFormula :=
  binaryHistoryWith (binaryStep states code table) initial terminal

theorem binaryHistory_closed (initial : Nat → Levels → UncheckedSetFormula) (terminal : Levels → UncheckedSetFormula)
    (initialScope : ∀ {d z c}, z < d → inScope d c → Scoped d (initial z c))
    (terminalScope : ∀ {d c}, inScope d c → Scoped d (terminal c)) :
    Closed (binaryHistory states code table initial terminal 0) :=
  binaryHistoryWith_closed _ (scope_binaryStep states code table) initial terminal initialScope terminalScope

/-- Flat compact edges; the caller controls the two endpoint formulas. -/
def binaryHistoryCompact (initial : Nat → Levels → UncheckedSetFormula) (terminal : Levels → UncheckedSetFormula) :
    UncheckedSetFormula :=
  binaryHistoryWith (binaryStepCompact states code table) initial terminal

theorem binaryHistoryCompact_closed (initial : Nat → Levels → UncheckedSetFormula) (terminal : Levels → UncheckedSetFormula)
    (initialScope : ∀ {d z c}, z < d → inScope d c → Scoped d (initial z c))
    (terminalScope : ∀ {d c}, inScope d c → Scoped d (terminal c)) :
    Closed (binaryHistoryCompact states code table initial terminal 0) :=
  binaryHistoryWith_closed _ (scope_binaryStepCompact states code table) initial terminal initialScope terminalScope

/-- The standard enumeration and inclusion into naturals for finite labels. -/
def finBinaryHistory {n : Nat} (table : Transition (Fin n))
    (initial : Nat → Levels → UncheckedSetFormula) (terminal : Levels → UncheckedSetFormula) : Formula :=
  binaryHistory (List.finRange n) Fin.val table initial terminal 0

end OpenTuring.Logic.Membership.UncheckedSetFormula
