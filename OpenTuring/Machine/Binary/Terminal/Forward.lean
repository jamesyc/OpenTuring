module

public import OpenTuring.Machine.Binary.Terminal.Simulation

/-! Recover the total terminal-machine trace from a successful finite partial
run. This direction needs no initial activity assumption, including length zero. -/
@[expose] public section
namespace OpenTuring.Machine.Binary.Terminal

variable {N : Nat}

theorem steps_of_advance (M : TM N) {start finish : Config N} {n : Nat}
    (run : OpenTuring.PartialRun.advance (runningStep M) start n = some finish) :
    M.steps n start = finish := by
  induction n generalizing start with
  | zero => exact Option.some.inj run
  | succ n ih =>
      rw [OpenTuring.PartialRun.advance_succ_left] at run
      by_cases halted : (M.step start).IsHalted
      · simp [runningStep, halted] at run
      · have rest : OpenTuring.PartialRun.advance (runningStep M) (M.step start) n = some finish := by
          simpa only [runningStep, halted, ite_false, Option.bind_some] using run
        simpa only [TM.steps_succ] using ih rest

theorem reaches_of_advance (M : TM N) {start finish : Config N} {n : Nat}
    (run : OpenTuring.PartialRun.advance (runningStep M) start n = some finish) :
    M.Reaches start finish := ⟨n, steps_of_advance M run⟩

end OpenTuring.Machine.Binary.Terminal
