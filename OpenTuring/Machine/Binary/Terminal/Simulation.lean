module

public import OpenTuring.Machine.Binary.Terminal
public import OpenTuring.Machine.PartialRun

/-! Relate the terminal-row machine's total step on configurations to the partial
transition used by OpenTuring's segment simulation. -/

@[expose] public section
namespace OpenTuring.Machine.Binary.Terminal

variable {N : Nat}

/-- A step that enters a terminal configuration ends the partial run. -/
def runningStep (M : TM N) (c : Config N) : Option (Config N) :=
  let d := M.step c
  if d.IsHalted then none else some d

private theorem advance_running (M : TM N) (c : Config N) (active : ¬c.IsHalted) (n : Nat) :
    OpenTuring.PartialRun.advance (runningStep M) c n =
      if (M.steps n c).IsHalted then none else some (M.steps n c) := by
  induction n with
  | zero => simp [active]
  | succ n ih =>
    rw [OpenTuring.PartialRun.advance_succ, ih]
    by_cases stopped : (M.steps n c).IsHalted
    · have stillStopped := TM.isHalted_steps_mono M stopped (Nat.le_succ n)
      simp [stopped, stillStopped]
    · simp [stopped, runningStep, TM.steps_succ']

theorem haltsFrom_iff_partial (M : TM N) (c : Config N) (active : ¬c.IsHalted) :
    M.HaltsFrom c ↔ OpenTuring.PartialRun.Halts (runningStep M) c := by
  rw [OpenTuring.PartialRun.halts_iff_exists_none]
  apply exists_congr
  intro n
  rw [advance_running M c active n]
  by_cases stopped : (M.steps n c).IsHalted <;> simp [stopped]

/-- A total run between active configurations agrees with the partial run. -/
theorem advance_to_active (M : TM N) {c : Config N} {n : Nat}
    (start : ¬c.IsHalted) (finish : ¬(M.steps n c).IsHalted) :
    OpenTuring.PartialRun.advance (runningStep M) c n = some (M.steps n c) :=
  (advance_running M c start n).trans (ite_eq_right finish)

end OpenTuring.Machine.Binary.Terminal
