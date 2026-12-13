module
public import Foundation.FirstOrder.SetTheory.Recursion.Seq

/- The recursion formulas are adapted from Foundation's
   FirstOrder/SetTheory/Recursion/Blueprint.lean, under the Apache License,
   Version 2.0. See Vendor/FOUNDATION_LICENSE. -/

/-! First-order syntax for ordinal recursion with fixed parameters.
The graph's argument order is value, history, then the parameters. -/
@[expose] public section

namespace OpenTuring.SetTheory.Recursion

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

structure RecursionBlueprint (k : Nat) where
  graph : SetTheorySemisentence (k + 2)

variable {k : Nat}

def RecursionBlueprint.isAttempt_dfn (p : RecursionBlueprint k) : SetTheorySemisentence (k + 1) :=
  f“f.
    :Seq f ∧
    ∀ β ∈ !lh.dfn f, ∀ y, !kpair.dfn β y ∈ f ↔ y = !p.graph (!restrict.dfn f β) ⋯”

def RecursionBlueprint.result_dfn (p : RecursionBlueprint k) : SetTheorySemisentence (k + 2) :=
  “y x. (!IsOrdinal.dfn x → ∃ f, !p.isAttempt_dfn f ⋯ ∧
      (∀ z, !SetTheory.succ.dfn z x → !lh.dfn z f) ∧ x ∼[f] y) ∧
    (¬!IsOrdinal.dfn x → !isEmpty y)”

end OpenTuring.SetTheory.Recursion
