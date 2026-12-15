module

public import OpenTuring.Machine.Binary.Terminal
public import OpenTuring.Machine.Packed
public import OpenTuring.Encoding.Bits

/-! Exact-step correspondence between terminal machines and packed tapes.

Terminal machines retain the final write and move and then stutter. Packed
machines retain that same final move, then have an undefined next step. The
totalized packed runner below makes the difference explicit, so finite replay
can certify terminal-machine prefixes without changing the time convention.
-/

@[expose] public section
namespace OpenTuring.Machine.Binary.Terminal
open OpenTuring.Encoding.Bits

variable {N : Nat} {format : Packed.RowFormat}

/-- The unique terminal label is the first label after the working states. -/
def packedState : Option (Fin N) → Nat
  | none => N
  | some q => q.val

def Transition.packedRow (t : Transition N) : Packed.Row :=
  ⟨packedState t.next, t.write, match t.dir with | .left => false | .right => true⟩

/-- Agreement is on every working row, including terminal writes and moves. -/
structure PackedAgreement (M : TM N) (m : Packed.Machine format) : Prop where
  working : m.workingStates = N
  rows : ∀ (q : Fin N) (b : Bool), m.table.lookup (2 * q.val + b.toNat) =
    Packed.RowFormat.encode (M.trans q b).packedRow

def ZConfig.pack (z : ZConfig N) : Packed.Configuration :=
  ⟨packedState z.state, bits z.tape.left, bits (z.tape.cur :: z.tape.right)⟩

/-- Retain terminal configurations to match the total terminal-machine runner. -/
def totalPackedStep (m : Packed.Machine format) (c : Packed.Configuration) :
    Packed.Configuration := (Packed.step m c).getD c

namespace PackedAgreement
variable {M : TM N} {m : Packed.Machine format} (h : PackedAgreement M m)

theorem terminal_iff (z : ZConfig N) :
    N ≤ z.pack.state ↔ z.IsHalted := by
  cases z with
  | mk state head tape =>
    cases state with
    | none => simp [ZConfig.pack, packedState, ZConfig.IsHalted]
    | some q => simp [ZConfig.pack, packedState, ZConfig.IsHalted, Nat.not_le_of_gt q.isLt]

private theorem decide_bit_toNat (n : Nat) :
    (decide (n % 2 = 1)).toNat = n % 2 := by
  by_cases h : n % 2 = 1
  · simp [h]
  · simp [h]; omega

private theorem row_next (r : Packed.Row) : Packed.RowFormat.encode r / 4 = r.next :=
  congrArg Packed.Row.next (Packed.RowFormat.decode_encode r)

private theorem row_write (r : Packed.Row) :
    Packed.RowFormat.encode r / 2 % 2 = r.write.toNat := by
  have law := congrArg (fun s : Packed.Row => s.write.toNat)
    (Packed.RowFormat.decode_encode r)
  simpa only [Packed.RowFormat.decode, decide_bit_toNat] using law

private theorem row_right (r : Packed.Row) :
    Packed.RowFormat.encode r % 2 = r.right.toNat := by
  have law := congrArg (fun s : Packed.Row => s.right.toNat)
    (Packed.RowFormat.decode_encode r)
  simpa only [Packed.RowFormat.decode, decide_bit_toNat] using law

include h

theorem step (z : ZConfig N) :
    (M.zstep z).pack = totalPackedStep m z.pack := by
  rcases z with ⟨state, pos, L, b, R⟩
  cases state with
  | none => simp [TM.zstep, ZConfig.pack, packedState, totalPackedStep, Packed.step, h.working]
  | some q =>
    have active : ¬ N ≤ q.val := Nat.not_le_of_gt q.isLt
    have cell : bits (b :: R) % 2 = b.toNat := by cases b <;> simp [bits, bit]
    have tail : bits (b :: R) / 2 = bits R := bits_div b R
    unfold totalPackedStep Packed.step
    simp only [ZConfig.pack, packedState, h.working, active, ↓reduceIte, cell, tail, h.rows, row_next, row_write, row_right]
    generalize ht : M.trans q b = t
    rcases t with ⟨w, d, next⟩
    have hr : bits R = (if R.head?.getD false then 1 else 0) + 2 * bits R.tail := by
      cases R with
      | nil => rfl
      | cons r rs => exact bits_cons r rs
    cases d <;> cases w <;>
      simp [TM.zstep, ht, Transition.packedRow, packedState,
        Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft, Zipper.moveRight,
        bits_cons, bits_div_two, bits_mod_two] <;>
      omega

theorem steps (z : ZConfig N) (n : Nat) :
    (M.zsteps n z).pack = (totalPackedStep m)^[n] z.pack := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [TM.zsteps_succ, ih, h.step, Function.iterate_succ_apply]

/-- A successful partial packed prefix is also the corresponding total prefix. -/
theorem replay {z : ZConfig N} {n : Nat} {finish : Packed.Configuration}
    (run : OpenTuring.PartialRun.advance (Packed.step m) z.pack n = some finish) :
    (M.zsteps n z).pack = finish := by
  induction n generalizing z with
  | zero => exact Option.some.inj run
  | succ n ih =>
    rw [OpenTuring.PartialRun.advance_succ_left] at run
    cases first : Packed.step m z.pack with
    | none => simp [first] at run
    | some middle =>
      have forward : (M.zstep z).pack = middle := by
        rw [h.step, totalPackedStep, first]; rfl
      rw [TM.zsteps_succ]
      apply ih
      simpa only [first, Option.bind_some, forward] using run

/-- A checked live endpoint proves all earlier native times are live too. -/
theorem prefix_not_halted [NeZero N] {n : Nat} {finish : Packed.Configuration}
    (run : OpenTuring.PartialRun.advance (Packed.step m) (ZConfig.init (N := N)).pack n = some finish)
    (live : finish.state < N) {k : Nat} (bound : k ≤ n) :
    ¬ M.HaltsIn k Config.init := by
  intro halted
  have later := M.isHalted_steps_mono halted bound
  have stopped : (M.zsteps n ZConfig.init).IsHalted := by
    rw [← ZConfig.isHalted_toConfig, TM.zsteps_toConfig, ZConfig.init_toConfig]
    exact later
  have size := (terminal_iff _).mpr stopped
  rw [h.replay run] at size
  exact Nat.not_le_of_gt live size

end PackedAgreement
end OpenTuring.Machine.Binary.Terminal
