module

public import OpenTuring.Machine.Packed.SymbolicTable
public import OpenTuring.Logic.BinaryHaltingFormula.Syntax

open OpenTuring.Logic.Membership

/-! Compile packed rows to a membership sentence while retaining their
literal state numerals and terminal convention. -/

@[expose] public section

namespace OpenTuring.Logic.Membership.UncheckedSetFormula

open OpenTuring.Machine.Packed

variable {format : RowFormat}

/-- The literal machine starts at `start` with both tape halves zero. -/
def packedHalting (m : Machine format) (start : Nat) : Formula :=
  binaryHalting (stateEncoding m start) (symbolicTable m start) (startLabel m start)

theorem packedHalting_closed (m : Machine format) (start : Nat) :
    Closed (packedHalting m start) :=
  binaryHalting_closed _ _ _

/-- The standard packed-machine start is state zero on a blank tape. -/
def packedBlankHalting (m : Machine format) : Formula := packedHalting m 0

/-- Keep the sparse symbolic labels and row order. Only their numeral
tests change, including a nonzero start and out-of-range destinations. -/
def packedHaltingCompact (m : Machine format) (start : Nat) : Formula :=
  binaryHaltingCompact (stateEncoding m start) (symbolicTable m start) (startLabel m start)

theorem packedHaltingCompact_closed (m : Machine format) (start : Nat) :
    Closed (packedHaltingCompact m start) :=
  binaryHaltingCompact_closed _ _ _

def packedBlankHaltingCompact (m : Machine format) : Formula := packedHaltingCompact m 0

end OpenTuring.Logic.Membership.UncheckedSetFormula

namespace OpenTuring.Logic.Membership
open OpenTuring.Machine.Packed

/-- Reproduce the historical unary packed sentence exactly. -/
def packedHaltingSentenceUnary {format : RowFormat} (m : Machine format) (start : Nat := 0) : Sentence :=
  ⟨UncheckedSetFormula.packedHalting m start, UncheckedSetFormula.packedHalting_closed m start⟩

/-- A compact blank-tape sentence for any row format and initial state. -/
def packedHaltingSentence {format : RowFormat} (m : Machine format) (start : Nat := 0) : Sentence :=
  ⟨UncheckedSetFormula.packedHaltingCompact m start, UncheckedSetFormula.packedHaltingCompact_closed m start⟩

end OpenTuring.Logic.Membership
