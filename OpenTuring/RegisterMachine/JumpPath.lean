module
public import OpenTuring.RegisterMachine.Basic

/-! Bounded traversal of unconditional register branches in a partial table. -/

@[expose] public section

namespace OpenTuring.RegisterMachine

variable {Reg : Type u} {Label : Type v}

/-- The traversal reports a missing row separately from an observed non-jump.
At the budget boundary the current row is left unread. -/
inductive JumpStop where
  | budget
  | missing
  | nonJump
  deriving DecidableEq, Repr

structure JumpEnd (Label : Type v) where
  label : Label
  reason : JumpStop
  deriving DecidableEq, Repr

def followJumps (rows : Label → Option (Instruction Reg Label)) : Nat → Label → JumpEnd Label
  | 0, start => ⟨start, .budget⟩
  | fuel + 1, start =>
    match rows start with
    | none => ⟨start, .missing⟩
    | some (.jmp next) => followJumps rows fuel next
    | some _ => ⟨start, .nonJump⟩

/-- A jump path records row equality and the scope of the source of each jump. -/
inductive JumpPath (rows : Label → Option (Instruction Reg Label)) (live : Label → Prop) :
    Label → Label → Prop
  | refl (start : Label) : JumpPath rows live start start
  | step {start next finish : Label} (inside : live start)
      (row : rows start = some (.jmp next)) (tail : JumpPath rows live next finish) :
      JumpPath rows live start finish

theorem followJumps_spec (rows : Label → Option (Instruction Reg Label)) (live : Label → Prop)
    (closed : ∀ {start next}, live start → rows start = some (.jmp next) → live next)
    (fuel : Nat) (start : Label) (inside : live start) :
    live (followJumps rows fuel start).label ∧
      JumpPath rows live start (followJumps rows fuel start).label := by
  induction fuel generalizing start with
  | zero => exact ⟨inside, .refl _⟩
  | succ fuel ih =>
    cases row : rows start with
    | none => simpa only [followJumps, row] using
        (show live start ∧ JumpPath rows live start start from ⟨inside, .refl _⟩)
    | some op =>
      cases op <;> simp only [followJumps, row] <;> try exact ⟨inside, .refl _⟩
      rename_i next
      obtain ⟨last, tail⟩ := ih next (closed inside row)
      exact ⟨last, .step inside row tail⟩

theorem followJumps_stop (rows : Label → Option (Instruction Reg Label))
    (fuel : Nat) (start : Label) :
    let result := followJumps rows fuel start
    match result.reason with
    | .budget => True
    | .missing => rows result.label = none
    | .nonJump => ∃ op, rows result.label = some op ∧ ∀ next, op ≠ .jmp next := by
  induction fuel generalizing start with
  | zero => trivial
  | succ fuel ih =>
    cases row : rows start with
    | none => simp [followJumps, row]
    | some op =>
      cases op <;> simp only [followJumps, row]
      · exact ⟨.inc _ _, rfl, fun _ h => by cases h⟩
      · exact ⟨.decNZ _ _ _, rfl, fun _ h => by cases h⟩
      · exact ih _
      · exact ⟨.halt, rfl, fun _ h => by cases h⟩

/-- Replay in any native program that agrees on the certified jump rows. -/
theorem JumpPath.run [DecidableEq Reg] {rows : Label → Option (Instruction Reg Label)}
    {live : Label → Prop} {start finish : Label} (path : JumpPath rows live start finish)
    (program : Program Reg Label)
    (agrees : ∀ {i j}, live i → rows i = some (.jmp j) → program i = .jmp j)
    (regs : Reg → Nat) :
    ∃ n, OpenTuring.PartialRun.advance (OpenTuring.RegisterMachine.step program) ⟨start, regs⟩ n = some ⟨finish, regs⟩ := by
  induction path with
  | refl => exact ⟨0, rfl⟩
  | step inside row _ ih =>
    obtain ⟨n, ran⟩ := ih
    refine ⟨n + 1, ?_⟩
    rw [OpenTuring.PartialRun.advance_succ_left]
    simpa [OpenTuring.RegisterMachine.step, agrees inside row] using ran

end OpenTuring.RegisterMachine
