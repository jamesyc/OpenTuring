module
public import OpenTuring.Machine.Binary.Terminal
public import OpenTuring.Machine.Binary.Zipper

/-! Project a machine with terminal actions to a partial binary table. A terminal
write and move is observable in the total run only. At that time the projected
configuration is already absent, and remains absent at every later time. -/
@[expose] public section
namespace OpenTuring.Machine.Binary.Terminal

variable {N : Nat}

def Transition.toAction (a : Transition N) : Option (Binary.Action (Fin N)) :=
  a.next.map fun q => ⟨a.write, a.dir, q⟩

def TM.partialTable (M : TM N) : Binary.Transition (Fin N) :=
  fun q b => (M.trans q b).toAction

def ZConfig.project (z : ZConfig N) : Option (Binary.Zipper (Fin N)) :=
  z.state.map fun q => ⟨q, z.head, z.tape.left, z.tape.cur, z.tape.right⟩

@[simp] theorem ZConfig.project_eq_none (z : ZConfig N) : z.project = none ↔ z.IsHalted :=
  Option.map_eq_none_iff

theorem TM.project_step (M : TM N) (z : ZConfig N) :
    (M.zstep z).project = z.project.bind (Binary.Zipper.step M.partialTable) := by
  rcases z with ⟨state, pos, tape⟩
  cases state with
  | none => rfl
  | some q =>
    simp only [TM.zstep, ZConfig.project, Option.map_some, Option.bind_some,
      Binary.Zipper.step, TM.partialTable]
    generalize M.trans q tape.cur = a
    rcases a with ⟨w, d, nq⟩
    cases nq <;> cases d <;> rfl

theorem TM.project_steps (M : TM N) (z : ZConfig N) (n : Nat) :
    (M.zsteps n z).project =
      z.project.bind fun start => PartialRun.advance (Binary.Zipper.step M.partialTable) start n := by
  induction n with
  | zero => simp [TM.zsteps, PartialRun.advance]
  | succ n ih =>
    rw [TM.zsteps_succ', TM.project_step, ih, Option.bind_assoc]
    simp only [PartialRun.advance_succ]

theorem TM.project_blank [NeZero N] (M : TM N) (n : Nat) :
    (M.zsteps n ZConfig.init).project =
      PartialRun.advance (Binary.Zipper.step M.partialTable) (Binary.Zipper.blank 0) n :=
  M.project_steps _ _

theorem TM.halts_iff_partialTable [NeZero N] (M : TM N) :
    M.Halts ↔ ∃ n, PartialRun.advance (Binary.Zipper.step M.partialTable)
      (Binary.Zipper.blank 0) n = none := by
  simp only [M.halts_iff_zsteps, ← M.project_blank, ZConfig.project_eq_none]

end OpenTuring.Machine.Binary.Terminal
