module

public import Mathlib.SetTheory.ZFC.Basic


@[expose] public section
namespace OpenTuring.SetTheory.Standard

/-- The von Neumann numeral built inside Mathlib's cumulative hierarchy. -/
def natSet : Nat → ZFSet.{0}
  | 0 => ∅
  | n + 1 => insert (natSet n) (natSet n)

/-- The set of standard von Neumann numerals. -/
noncomputable def natSetOmega : ZFSet.{0} := ZFSet.range natSet

end OpenTuring.SetTheory.Standard
