module
public import OpenTuring.Logic.BinaryHistoryFormula.Scoped

/-! Typed observation templates independent of zipper execution and model semantics. -/
@[expose] public section
namespace OpenTuring.Logic.Membership
open OpenTuring.Machine.Binary (StateEncoding)
open OpenTuring.Logic.FirstOrder.Internal

/-- A custom endpoint gets three in-scope coordinates, at any binder depth. -/
abbrev Observation := ∀ {d : Nat}, Configuration (Level d) → ScopedFormula d

namespace Observation
open UncheckedSetFormula

def atState {Q : Type v} (labels : StateEncoding Q) (q : Q) : Observation :=
  fun c => ScopedFormula.compactNumeral (labels.code q) c.state

/-- Adapt a typed endpoint to the raw history builder. The builder supplies
in-scope coordinates at every use, as certified by `binaryHistoryWith_closed`. -/
def erase (test : Observation) (c : Levels) : UncheckedSetFormula := fun d =>
  if h : c.state < d ∧ c.left < d ∧ c.right < d then (test (Coordinates.ofLevels c h)).formula else .bot

theorem scope (test : Observation) {d c} (h : inScope d c) : Scoped d (erase test c) := by
  unfold Scoped erase
  unfold inScope at h
  rw [dite_eq_left h]
  exact (test (Coordinates.ofLevels c h)).bound

/-- Match the state and both encoded half tapes. -/
def atConfiguration {Q : Type v} (labels : StateEncoding Q) (q : Q) (left right : Nat) : Observation :=
  fun c => (atState labels q c).both
    ((ScopedFormula.compactNumeral left c.left).both (ScopedFormula.compactNumeral right c.right))

end Observation
end OpenTuring.Logic.Membership
