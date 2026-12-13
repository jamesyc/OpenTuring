module
import OpenTuring.Arithmetic.Model.BinaryHistory.Complexity

open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory OpenTuring.Machine.Binary.Terminal

example {n : Nat} [NeZero n] (m : TM n) : IsSigmaOne (sigma1Halts m) :=
  sigma1Halts_isSigmaOne m

set_option warningAsError true in
assert_not_imported OpenTuring.Arithmetic.Model.BinaryHistory
  OpenTuring.Arithmetic.Model.PA.Axioms OpenTuring.Arithmetic.Model.BinaryHistory.Progress

example {n : Nat} [NeZero n] (M : TM n) : IsSigmaOne (haltingHistoryAt M) :=
  haltingHistoryAt_isSigmaOne M

example {n : Nat} [NeZero n] (M : TM n) (b : Nat) : IsSigmaOne (haltsWithin M b) :=
  haltsWithin_isSigmaOne M b
