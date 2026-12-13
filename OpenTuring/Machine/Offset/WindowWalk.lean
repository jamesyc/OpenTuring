module
public import OpenTuring.Machine.Offset.Window

@[expose] public section
namespace OpenTuring.Machine.Offset.Window

variable {format : OpenTuring.Machine.Packed.RowFormat}

/-- A right edge returns a usable boundary, while a missing left cell blocks a move. -/
inductive WalkOutcome where
  | stopped (window : Window)
  | rightEdge (window : Window)
  | leftEdge (window : Window)
  | fuelExhausted (window : Window)
  | halted (window : Window)
  deriving Repr

def WalkOutcome.forget : WalkOutcome → Option Window
  | .stopped w | .rightEdge w => some w
  | _ => none

/-- Inspect the initial window and at most `fuel` transitions. The scalar
loop carries the tape halves directly and builds a window only when it stops.
Use `WalkOutcome.forget` when only a usable stopping boundary is needed. -/
def runUntil (table : Table format) (stopState : Nat → Bool) (fuel : Nat) (w : Window) : WalkOutcome :=
  loop fuel w.state w.left w.right
where
  loop : Nat → Nat → List Bool → List Bool → WalkOutcome
    | 0, q, l, r =>
      if stopState q then .stopped ⟨q, l, r⟩
      else if r.isEmpty then .rightEdge ⟨q, l, r⟩
      else .fuelExhausted ⟨q, l, r⟩
    | n + 1, q, l, r =>
      if stopState q then .stopped ⟨q, l, r⟩ else
      match r with
      | [] => .rightEdge ⟨q, l, []⟩
      | b :: rs =>
        match rowFast table q b with
        | 0 => .halted ⟨q, l, r⟩
        | code + 1 =>
          if bit (code / 2) then loop n (code / 4) (bit code :: l) rs else
          match l with
          | [] => .leftEdge ⟨q, l, r⟩
          | x :: xs => loop n (code / 4) xs (x :: bit code :: rs)

/-- A successful bounded walk gives an exact run of the ordinary window semantics. -/
theorem runUntil_sound {table : Table format} {stopState : Nat → Bool} {fuel : Nat} {w v : Window}
    (h : (runUntil table stopState fuel w).forget = some v) :
    ∃ n ≤ fuel, OpenTuring.PartialRun.advance (OpenTuring.Machine.Offset.Window.step table) w n = some v := by
  induction fuel generalizing w with
  | zero =>
    rcases w with ⟨q,l,r⟩
    simp only [runUntil, runUntil.loop] at h
    split at h
    · exact ⟨0, Nat.le_refl _, h⟩
    · split at h
      · exact ⟨0, Nat.le_refl _, h⟩
      · contradiction
  | succ fuel ih =>
    rcases w with ⟨q,l,r⟩
    have advance {y : Window} (step : Window.step table ⟨q,l,r⟩ = some y)
        (rest : (runUntil table stopState fuel y).forget = some v) :
        ∃ n ≤ fuel+1, OpenTuring.PartialRun.advance (OpenTuring.Machine.Offset.Window.step table) ⟨q,l,r⟩ n = some v := by
      obtain ⟨n, bound, ran⟩ := ih rest
      exact ⟨n+1, Nat.succ_le_succ bound, by rw [OpenTuring.PartialRun.advance, step]; exact ran⟩
    simp only [runUntil, runUntil.loop] at h
    split at h
    · exact ⟨0, Nat.zero_le _, h⟩
    · cases r with
      | nil => exact ⟨0, Nat.zero_le _, h⟩
      | cons b rs =>
        cases op : rowFast table q b with
        | zero => simp [op, WalkOutcome.forget] at h
        | succ code =>
          have row := (rowFast_eq table q b).symm.trans op
          cases dir : bit (code/2) with
          | true =>
            exact advance (y := ⟨code/4, bit code :: l, rs⟩)
              (by simp [Window.step, stepBy, row, dir])
              (by simpa only [runUntil, op, dir, ite_true] using h)
          | false =>
            cases l with
            | nil => simp [op, dir, WalkOutcome.forget] at h
            | cons x xs =>
              exact advance (y := ⟨code/4, xs, x :: bit code :: rs⟩)
                (by simp [Window.step, stepBy, row, dir])
                (by simpa only [runUntil, op, dir, Bool.false_eq_true, ite_false] using h)

end OpenTuring.Machine.Offset.Window
