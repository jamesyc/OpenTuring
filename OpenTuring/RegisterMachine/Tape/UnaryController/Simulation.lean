module
public import OpenTuring.RegisterMachine.Tape.UnaryController.Routes
public import OpenTuring.RegisterMachine.Decoder.Soundness
@[expose] public section
namespace OpenTuring.RegisterMachine.UnaryController

open OpenTuring.Machine.Binary.Terminal
open OpenTuring.RegisterMachine OpenTuring.RegisterMachine.UnaryDecoder

variable {N w R : Nat} {machine : TM N} {cells : Nat → List Bool}
variable {Label : Type u} [DecidableEq Label]
variable {hw : LeftShiftArithHW N R} {success : Fin N} {delay : Nat}
variable (widthPositive : 0 < w)

/-- The controller endpoint required by a logical program label. -/
def finish (program : Program (Fin R) Label) (words : Label → Fin N × Nat)
    (pc : Label) : Option (Fin N × Nat) :=
  if program pc = .halt then none else some (words pc)

/-- Each nonterminal logical instruction has the corresponding literal selector. -/
def SelectorCorrect (hw : LeftShiftArithHW N R) (program : Program (Fin R) Label) (words : Label → Fin N × Nat)
    (pc : Label) : Prop :=
  match program pc with
  | .inc register _ => (words pc).1 = hw.chainI (register.val + 2)
  | .decNZ register _ _ => (words pc).1 = zeroSelector hw register
  | .jmp _ => False
  | .halt => True

/-- The finite data required to connect a register program to this controller.
Positive branches excluded by the support mask require no controller route. -/
structure Wiring (machine : TM N) (cells : Nat → List Bool)
    (hw : LeftShiftArithHW N R) (success : Fin N) (widthPositive : 0 < w) (program : Program (Fin R) Label) (words : Label → Fin N × Nat)
    (mask : Label → Fin R → Bool) : Prop where
  supports : ∀ pc, (program pc).Supports mask pc
  selectors : ∀ pc, SelectorCorrect hw program words pc
  increment : ∀ pc register next, program pc = .inc register next →
    ∃ route, checkRoute (machine := machine) (cells := cells) hw widthPositive (OpenTuring.Store.set (mask pc) register true) success ⟨0, widthPositive⟩
      (words pc).2 (finish program words next) route = true
  decrementZero : ∀ pc register zero positive, program pc = .decNZ register zero positive →
    ∃ route, checkRoute (machine := machine) (cells := cells) hw widthPositive (OpenTuring.Store.set (mask pc) register false) hw.readZero ⟨0, widthPositive⟩
      (words pc).2 (finish program words zero) route = true
  decrementPositive : ∀ pc register zero positive,
    program pc = .decNZ register zero positive → mask pc register = true →
    ∃ route, checkRoute (machine := machine) (cells := cells) hw widthPositive (mask pc) success ⟨0, widthPositive⟩ (words pc).2 (finish program words positive) route = true

/-- Nonterminal frames are issued selectors. A logical terminal frame retains
an active physical configuration whose finite continuation halts. -/
def frame (machine : TM N) (cells : Nat → List Bool) (program : Program (Fin R) Label) (words : Label → Fin N × Nat)
    (mask : Label → Fin R → Bool) (s : State (Fin R) Label) (c : Config N) : Prop :=
  Supported (mask s.pc) s.regs ∧
    if program s.pc = .halt then ¬c.IsHalted ∧ machine.HaltsFrom c
    else ∃ base padding right, c = (issued cells (words s.pc).1 (words s.pc).2
      base padding s.regs right).toConfig

private theorem entry_active (state : Fin N) (head : Fin w) (address : Nat)
    (base : Int) (padding : Nat) (registers : Fin R → Nat) (right : List Bool) :
    ¬(entry cells state head address base padding registers right).toConfig.IsHalted := by
  simp [entry, fileEntry, ZConfig.toConfig, Config.IsHalted]

private theorem issued_active (state : Fin N) (address : Nat) (base : Int)
    (padding : Nat) (registers : Fin R → Nat) (right : List Bool) :
    ¬(issued cells state address base padding registers right).toConfig.IsHalted := by
  simp [issued, fileIssued, NativeHandoff.capFrame, ZConfig.toConfig, Config.IsHalted]

theorem frame_active {program : Program (Fin R) Label} {words : Label → Fin N × Nat}
    {mask : Label → Fin R → Bool} {s : State (Fin R) Label} {c : Config N}
    (represented : frame machine cells program words mask s c) : ¬c.IsHalted := by
  by_cases halted : program s.pc = .halt
  · have terminal := represented.2
    rw [ite_eq_left halted] at terminal
    exact terminal.1
  · have physical : ∃ base padding right, c = (issued cells (words s.pc).1 (words s.pc).2
        base padding s.regs right).toConfig :=
      by simpa only [ite_eq_right halted] using represented.2
    obtain ⟨base, padding, right, rfl⟩ := physical
    exact issued_active (cells := cells) _ _ _ _ _ _

private theorem partial_of_steps {start target : Config N} {steps : Nat}
    (active : ¬start.IsHalted) (finishActive : ¬target.IsHalted)
    (run : machine.steps steps start = target) :
    OpenTuring.PartialRun.advance (runningStep machine) start steps = some target := by
  have execution := advance_to_active machine active (by rw [run]; exact finishActive)
  simpa only [run] using execution

variable (h : ControllerHandoff machine hw success delay)
variable (cells_length : ∀ addr, (cells addr).length = w)

include h cells_length

private theorem finish_step (program : Program (Fin R) Label) (words : Label → Fin N × Nat)
    (mask : Label → Fin R → Bool) (next : Label) (registers : Fin R → Nat)
    (postMask : Fin R → Bool) (postSupported : Supported postMask registers)
    (nextSupported : Supported (mask next) registers)
    (state : Fin N) (address : Nat) (base : Int) (padding : Nat) (right : List Bool)
    (route : Route R w machine cells) (checked : checkRoute (machine := machine) (cells := cells) hw widthPositive postMask state ⟨0, widthPositive⟩ address (finish program words next) route = true)
    (start : Config N) (active : ¬start.IsHalted)
    (arithmetic : ∃ k, 0 < k ∧ machine.steps k start =
      (entry cells state ⟨0, widthPositive⟩ address base padding registers right).toConfig) :
    ReachesFrame (runningStep machine) (frame machine cells program words mask) start ⟨next, registers⟩ := by
  have routed := route_sound widthPositive h cells_length postMask route state ⟨0, widthPositive⟩ address (finish program words next)
    checked registers postSupported base padding right
  obtain ⟨first, positive, arithmeticRun⟩ := arithmetic
  by_cases terminal : program next = .halt
  · have halting : machine.HaltsFrom (entry cells state ⟨0, widthPositive⟩ address base padding registers right).toConfig := by
      simpa only [finish, terminal, ite_eq_left, RouteResult, FileRouteResult] using routed
    refine ⟨first, (entry cells state ⟨0, widthPositive⟩ address base padding registers right).toConfig, positive,
      partial_of_steps active (entry_active (cells := cells) _ _ _ _ _ _ _) arithmeticRun, ?_⟩
    refine ⟨nextSupported, ?_⟩
    simpa only [terminal, ite_eq_left] using
      (And.intro (entry_active (cells := cells) state ⟨0, widthPositive⟩ address base padding registers right) halting)
  · have reached : ∃ k, 0 < k ∧ machine.steps k
        (entry cells state ⟨0, widthPositive⟩ address base padding registers right).toConfig =
        (issued cells (words next).1 (words next).2 base padding registers right).toConfig := by
      simpa only [finish, terminal, ite_false, RouteResult, FileRouteResult, issued] using routed
    obtain ⟨last, _, controllerRun⟩ := reached
    have complete : machine.steps (first + last) start =
        (issued cells (words next).1 (words next).2 base padding registers right).toConfig := by
      rw [TM.steps_add, arithmeticRun, controllerRun]
    refine ⟨first + last, (issued cells (words next).1 (words next).2 base padding registers right).toConfig,
      by omega, partial_of_steps active (issued_active (cells := cells) _ _ _ _ _ _) complete, ?_⟩
    refine ⟨nextSupported, ?_⟩
    simp only [terminal, ite_false]
    exact ⟨base, padding, right, rfl⟩

/-- The physical routines satisfy OpenTuring's shared decoder soundness API. -/
theorem Wiring.decoderSoundness {program : Program (Fin R) Label}
    {words : Label → Fin N × Nat} {mask : Label → Fin R → Bool}
    (wired : Wiring machine cells hw success widthPositive program words mask) :
    DecoderSoundness (fun pc instruction => program pc = instruction)
      (runningStep machine) (frame machine cells program words mask) where
  steps := {
    increment := by
      intro s c register next represented instruction
      have active := frame_active represented
      have supported := represented.1
      have physical : ∃ base padding right, c = (issued cells (words s.pc).1 (words s.pc).2
          base padding s.regs right).toConfig := by
        simpa only [instruction, reduceCtorEq, ite_false] using represented.2
      obtain ⟨base, padding, right, rfl⟩ := physical
      have selector : (words s.pc).1 = hw.chainI (register.val + 2) := by
        simpa only [SelectorCorrect, instruction] using wired.selectors s.pc
      have post := supported.update_true register (s.regs register + 1)
      have inclusion : MaskLe (OpenTuring.Store.set (mask s.pc) register true) (mask next) := by
        simpa only [instruction, Instruction.Supports] using wired.supports s.pc
      obtain ⟨route, checked⟩ := wired.increment s.pc register next instruction
      apply finish_step widthPositive h cells_length program words mask next _ _ post (post.mono inclusion)
        success (words s.pc).2 base (padding + 1) right route checked _ active
      simpa only [selector] using increment_issued widthPositive h cells_length s.regs register (words s.pc).2 base padding right
    decrementZero := by
      intro s c register zero positive represented instruction zeroValue
      have active := frame_active represented
      have supported := represented.1
      have physical : ∃ base padding right, c = (issued cells (words s.pc).1 (words s.pc).2
          base padding s.regs right).toConfig := by
        simpa only [instruction, reduceCtorEq, ite_false] using represented.2
      obtain ⟨base, padding, right, rfl⟩ := physical
      have selector : (words s.pc).1 = zeroSelector hw register := by
        simpa only [SelectorCorrect, instruction] using wired.selectors s.pc
      have post := supported.remove_zero register zeroValue
      have inclusion : MaskLe (OpenTuring.Store.set (mask s.pc) register false) (mask zero) := by
        have supports := wired.supports s.pc
        rw [instruction] at supports
        exact supports.1
      obtain ⟨route, checked⟩ := wired.decrementZero s.pc register zero positive instruction
      apply finish_step widthPositive h cells_length program words mask zero _ _ post (post.mono inclusion)
        hw.readZero (words s.pc).2 base padding right route checked _ active
      simpa only [selector] using decrement_zero_issued widthPositive h cells_length s.regs register zeroValue
        (words s.pc).2 base padding right
    decrementPositive := by
      intro s c register zero positive value represented instruction positiveValue
      have active := frame_active represented
      have supported := represented.1
      have physical : ∃ base padding right, c = (issued cells (words s.pc).1 (words s.pc).2
          base padding s.regs right).toConfig := by
        simpa only [instruction, reduceCtorEq, ite_false] using represented.2
      obtain ⟨base, padding, right, rfl⟩ := physical
      have selector : (words s.pc).1 = zeroSelector hw register := by
        simpa only [SelectorCorrect, instruction] using wired.selectors s.pc
      have allowed := supported.allowed_of_positive register (by omega)
      have post := supported.update_allowed register value allowed
      have inclusion : MaskLe (mask s.pc) (mask positive) := by
        have supports := wired.supports s.pc
        rw [instruction] at supports
        exact supports.2 allowed
      obtain ⟨route, checked⟩ := wired.decrementPositive s.pc register zero positive instruction allowed
      apply finish_step widthPositive h cells_length program words mask positive _ _ post (post.mono inclusion)
        success (words s.pc).2 base (padding + 1) right route checked _ active
      simpa only [selector] using decrement_positive_issued widthPositive h cells_length s.regs register value positiveValue
        (words s.pc).2 base padding right
    jump := by
      intro s c next _ instruction
      have impossible := wired.selectors s.pc
      simp only [SelectorCorrect, instruction] at impossible
  }
  halt := by
    intro s c represented instruction
    have terminal : ¬c.IsHalted ∧ machine.HaltsFrom c := by
      simpa only [frame, instruction, ite_eq_left] using represented.2
    exact (haltsFrom_iff_partial machine c terminal.1).mp terminal.2

/-- Every logical register instruction consumes a positive physical segment;
logical and physical halting therefore agree on represented configurations. -/
theorem Wiring.segmentSimulation {program : Program (Fin R) Label}
    {words : Label → Fin N × Nat} {mask : Label → Fin R → Bool}
    (wired : Wiring machine cells hw success widthPositive program words mask) :
    OpenTuring.Machine.Simulation.SegmentSimulation (step program)
      (runningStep machine) (frame machine cells program words mask) := by
  simpa only [true_and] using (Wiring.decoderSoundness widthPositive h cells_length wired).segmentSimulation program (fun _ => True)
    (fun _ _ => rfl) (fun _ _ => trivial)


/-- Native terminal-machine halting agrees in both directions with register
program halting at every configuration represented by the controller frame. -/
theorem Wiring.haltsFrom_iff {program : Program (Fin R) Label}
    {words : Label → Fin N × Nat} {mask : Label → Fin R → Bool}
    (wired : Wiring machine cells hw success widthPositive program words mask) {s : State (Fin R) Label} {c : Config N}
    (represented : frame machine cells program words mask s c) :
    machine.HaltsFrom c ↔ OpenTuring.PartialRun.Halts (step program) s :=
  (haltsFrom_iff_partial machine c (frame_active represented)).trans
    ((Wiring.segmentSimulation widthPositive h cells_length wired).halts_iff represented)


end OpenTuring.RegisterMachine.UnaryController
