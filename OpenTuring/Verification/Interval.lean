module
public import Init.Omega

@[expose] public section

namespace OpenTuring.Verification

/-- The predicate is true at every index in the half-open interval. -/
def Interval (p : Nat → Bool) (low high : Nat) : Prop :=
  ∀ i, low ≤ i → i < high → p i = true

theorem Interval.join {p : Nat → Bool} {low mid high : Nat}
    (left : Interval p low mid) (right : Interval p mid high) : Interval p low high := by
  intro i hlo hhi
  by_cases h : i < mid
  · exact left i hlo h
  · exact right i (by omega) hhi

/-- Check `count` consecutive indices starting at `low`. -/
def checkRange (p : Nat → Bool) (low : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => checkRange p low n && p (low + n)

theorem checkRange_sound {p : Nat → Bool} {low count : Nat}
    (h : checkRange p low count = true) : Interval p low (low + count) := by
  intro i hlo hhi
  induction count with
  | zero => omega
  | succ n ih =>
    obtain ⟨prev, last⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : i = low + n
    · exact e ▸ last
    · exact ih prev (by omega)

end OpenTuring.Verification
