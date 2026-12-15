module
public import OpenTuring.RegisterMachine.Tape.UnaryController.Simulation
public import OpenTuring.RegisterMachine.RegisterGuard
public import OpenTuring.RegisterMachine.Decoder.Forward
public import OpenTuring.Machine.Binary.Terminal.Forward
@[expose] public section
namespace OpenTuring.RegisterMachine.UnaryController.Prefix

open OpenTuring OpenTuring.RegisterMachine
open OpenTuring.Machine.Binary.Terminal

open OpenTuring.RegisterMachine.UnaryDecoder
open OpenTuring.RegisterMachine.UnaryController (FileZero fileEntry fileIssued FileRouteResult
  checkRoute checkRoute_knownZero file_route_sound file_decrement_zero zeroSelector Route finish)
variable {N w p : Nat} {machine : TM N} {cells : Nat → List Bool}
variable {hw : LeftShiftArithHW N (p + 1)} {success : Fin N} {delay : Nat}
variable (widthPositive : 0 < w)
variable {Label : Type u} [DecidableEq Label]

abbrev ghostRegister (p : Nat) : Fin (p + 1) := ⟨p, Nat.lt_succ_self _⟩


def restrictRegisters (registers : Fin (p + 1) → Nat) (r : Fin p) : Nat :=
  registers ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩

def prefixFile (registers : Fin (p + 1) → Nat) : List Nat := List.ofFn (restrictRegisters registers)

def entry (cells : Nat → List Bool) (state : Fin N) (head : Fin w) (address : Nat) (base : Int)
    (padding : Nat) (registers : Fin (p + 1) → Nat) (right : List Bool) : ZConfig N :=
  fileEntry cells state head address base padding (prefixFile registers) right

def issued (cells : Nat → List Bool) (state : Fin N) (address : Nat) (base : Int) (padding : Nat)
    (registers : Fin (p + 1) → Nat) (right : List Bool) : ZConfig N :=
  fileIssued cells state address base padding (prefixFile registers) right

theorem prefix_split (registers : Fin (p + 1) → Nat) (r : Fin (p + 1)) (bound : r.val < p) :
    prefixFile registers = regPrefix (restrictRegisters registers) ⟨r.val, bound⟩ ++
      registers r :: regSuffix (restrictRegisters registers) ⟨r.val, bound⟩ :=
  ofFn_split (restrictRegisters registers) ⟨r.val, bound⟩

theorem prefix_update (registers : Fin (p + 1) → Nat) (r : Fin (p + 1)) (bound : r.val < p) (value : Nat) :
    prefixFile (Store.set registers r value) =
      regPrefix (restrictRegisters registers) ⟨r.val, bound⟩ ++ value ::
        regSuffix (restrictRegisters registers) ⟨r.val, bound⟩ := by
  have project : restrictRegisters (Store.set registers r value) =
      Store.set (restrictRegisters registers) ⟨r.val, bound⟩ value := by
    funext j
    simp [restrictRegisters, Store.set, Fin.ext_iff]
  unfold prefixFile
  rw [project]
  exact ofFn_updateReg _ _ _

theorem prefix_zero (registers : Fin (p + 1) → Nat) (r : Fin (p + 1)) (bound : r.val < p)
    (zero : registers r = 0) : FileZero (prefixFile registers) r := by
  refine ⟨regPrefix (restrictRegisters registers) ⟨r.val, bound⟩,
    regSuffix (restrictRegisters registers) ⟨r.val, bound⟩, regPrefix_length _ _, ?_⟩
  simpa only [zero] using prefix_split registers r bound

theorem ghost_update {registers : Fin (p + 1) → Nat} (ghost : registers (ghostRegister p) = 1)
    (r : Fin (p + 1)) (bound : r.val < p) (value : Nat) :
    Store.set registers r value (ghostRegister p) = 1 := by
  have different : ghostRegister p ≠ r := by
    intro same
    have values := congrArg Fin.val same
    change p = r.val at values
    omega
  simpa only [Store.get_set_other _ _ _ _ different] using ghost

theorem supported_zero {support : Fin (p + 1) → Bool} {registers : Fin (p + 1) → Nat}
    (supported : Supported support registers) (ghost : registers (ghostRegister p) = 1)
    (r : Fin (p + 1)) (zero : support r = false) : FileZero (prefixFile registers) r := by
  have value := supported r zero
  have bound : r.val < p := by
    by_contra outside
    have same : r = ghostRegister p := Fin.ext (by
      change r.val = p
      have limit := r.isLt
      omega)
    subst r
    omega
  exact prefix_zero registers r bound value

def RouteResult (machine : TM N) (cells : Nat → List Bool) (finish : Option (Fin N × Nat)) (start : Config N)
    (base : Int) (padding : Nat) (registers : Fin (p + 1) → Nat) (right : List Bool) : Prop :=
  FileRouteResult machine cells finish start base padding (prefixFile registers) right

variable (h : ControllerHandoff machine hw success delay)
variable (cells_length : ∀ addr, (cells addr).length = w)

include h cells_length in
theorem route_sound (support : Fin (p + 1) → Bool) (route : Route (p + 1) w machine cells)
    (state : Fin N) (head : Fin w) (address : Nat) (finish : Option (Fin N × Nat))
    (checked : checkRoute hw widthPositive support state head address finish route = true)
    (registers : Fin (p + 1) → Nat) (supported : Supported support registers) (ghost : registers (ghostRegister p) = 1)
    (base : Int) (padding : Nat) (right : List Bool) :
    RouteResult machine cells finish (entry cells state head address base padding registers right).toConfig
      base padding registers right := by
  apply file_route_sound hw widthPositive h cells_length support route state head address finish checked (prefixFile registers)
  intro item member r annotation
  exact supported_zero supported ghost r (checkRoute_knownZero hw widthPositive support route state head address finish
    checked item member r annotation)

include h cells_length in
theorem file_increment (before after : List Nat) (value : Nat) (register : Fin (p + 1))
    (position : before.length = register.val) (address : Nat) (base : Int)
    (padding : Nat) (right : List Bool) :
    ∃ k, 0 < k ∧ machine.steps k
      (fileIssued cells (hw.chainI (register.val + 2)) address base padding
        (before ++ value :: after) right).toConfig =
      (fileEntry cells success ⟨0, widthPositive⟩ address base (padding + 1) (before ++ (value + 1) :: after) right).toConfig := by
  obtain ⟨bit, rest, contents⟩ := UnaryController.cells_nonempty widthPositive cells_length address
  have run := h.increment before after value padding bit (rest ++ right) (base - 1)
    (by rw [position]; have bound := register.isLt; omega)
  rw [UnaryController.fileEntry_zero widthPositive success address base (padding + 1) _ right bit rest contents]
  have sameBase : base - 1 + 1 = base := by omega
  simpa only [fileIssued, contents, List.cons_append, sameBase, position] using run

include h cells_length in
theorem file_decrement_positive (before after : List Nat) (value : Nat) (register : Fin (p + 1))
    (position : before.length = register.val) (address : Nat) (base : Int)
    (padding : Nat) (right : List Bool) :
    ∃ k, 0 < k ∧ machine.steps k
      (fileIssued cells (zeroSelector hw register) address base padding
        (before ++ (value + 1) :: after) right).toConfig =
      (fileEntry cells success ⟨0, widthPositive⟩ address base (padding + 1) (before ++ value :: after) right).toConfig := by
  obtain ⟨bit, rest, contents⟩ := UnaryController.cells_nonempty widthPositive cells_length address
  have run := h.decrement_positive before after value padding bit (rest ++ right) (base - 1)
    (by rw [position]; have bound := register.isLt; omega)
  rw [UnaryController.fileEntry_zero widthPositive success address base (padding + 1) _ right bit rest contents]
  have sameBase : base - 1 + 1 = base := by omega
  simpa only [fileIssued, contents, List.cons_append, sameBase, position, zeroSelector] using run
include h cells_length in
theorem increment_issued (registers : Fin (p + 1) → Nat) (r : Fin (p + 1)) (bound : r.val < p)
    (address : Nat) (base : Int) (padding : Nat) (right : List Bool) :
    ∃ k, 0 < k ∧ machine.steps k
      (issued cells (hw.chainI (r.val + 2)) address base padding registers right).toConfig =
      (entry cells success ⟨0, widthPositive⟩ address base (padding + 1) (Store.set registers r (registers r + 1)) right).toConfig := by
  unfold issued entry
  rw [prefix_split registers r bound, prefix_update registers r bound]
  exact file_increment widthPositive h cells_length (regPrefix (restrictRegisters registers) ⟨r.val, bound⟩)
    (regSuffix (restrictRegisters registers) ⟨r.val, bound⟩) (registers r) r
    (regPrefix_length _ _) address base padding right

include h cells_length in
theorem decrement_positive_issued (registers : Fin (p + 1) → Nat) (r : Fin (p + 1)) (bound : r.val < p)
    (value : Nat) (positive : registers r = value + 1)
    (address : Nat) (base : Int) (padding : Nat) (right : List Bool) :
    ∃ k, 0 < k ∧ machine.steps k
      (issued cells (zeroSelector hw r) address base padding registers right).toConfig =
      (entry cells success ⟨0, widthPositive⟩ address base (padding + 1) (Store.set registers r value) right).toConfig := by
  unfold issued entry
  rw [prefix_split registers r bound, prefix_update registers r bound, positive]
  exact file_decrement_positive widthPositive h cells_length (regPrefix (restrictRegisters registers) ⟨r.val, bound⟩)
    (regSuffix (restrictRegisters registers) ⟨r.val, bound⟩) value r
    (regPrefix_length _ _) address base padding right

include h cells_length in
theorem decrement_zero_issued (registers : Fin (p + 1) → Nat) (r : Fin (p + 1)) (bound : r.val < p)
    (zero : registers r = 0) (address : Nat) (base : Int) (padding : Nat) (right : List Bool) :
    ∃ k, 0 < k ∧ machine.steps k
      (issued cells (zeroSelector hw r) address base padding registers right).toConfig =
      (entry cells hw.readZero ⟨0, widthPositive⟩ address base padding registers right).toConfig :=
  file_decrement_zero hw widthPositive h cells_length (prefixFile registers) r (prefix_zero registers r bound zero) address base padding right

/-- The eight-coordinate store has only its first seven physical blocks. -/
def frame (machine : TM N) (cells : Nat → List Bool) (program : Program (Fin (p + 1)) Label) (words : Label → Fin N × Nat)
    (mask : Label → Fin (p + 1) → Bool) (s : State (Fin (p + 1)) Label) (c : Config N) : Prop :=
  Supported (mask s.pc) s.regs ∧ s.regs (ghostRegister p) = 1 ∧
    if program s.pc = .halt then ¬c.IsHalted ∧ machine.HaltsFrom c
    else ∃ base padding right, 0 < padding ∧ c = (issued cells (words s.pc).1 (words s.pc).2
      base padding s.regs right).toConfig

/-- Accepted operations are the original row and select only installed registers. -/
def accepts (program : Program (Fin (p + 1)) Label) (pc : Label) (instruction : Instruction (Fin (p + 1)) Label) : Prop :=
  program pc = instruction ∧ instruction.UsesOnly (fun r => decide (r.val < p))

def cutProgram (program : Program (Fin (p + 1)) Label) : Program (Fin (p + 1)) Label :=
  program.guardRegisters (fun r => decide (r.val < p))

private theorem entry_active (state : Fin N) (head : Fin w) (address : Nat)
    (base : Int) (padding : Nat) (registers : Fin (p + 1) → Nat) (right : List Bool) :
    ¬(entry cells state head address base padding registers right).toConfig.IsHalted := by
  simp [entry, fileEntry, ZConfig.toConfig, Config.IsHalted]

private theorem issued_active (state : Fin N) (address : Nat) (base : Int)
    (padding : Nat) (registers : Fin (p + 1) → Nat) (right : List Bool) :
    ¬(issued cells state address base padding registers right).toConfig.IsHalted := by
  simp [issued, fileIssued, NativeHandoff.capFrame, ZConfig.toConfig, Config.IsHalted]

theorem frame_active {program : Program (Fin (p + 1)) Label} {words : Label → Fin N × Nat}
    {mask : Label → Fin (p + 1) → Bool} {s : State (Fin (p + 1)) Label} {c : Config N}
    (represented : frame machine cells program words mask s c) : ¬c.IsHalted := by
  by_cases halted : program s.pc = .halt
  · have terminal := represented.2.2
    rw [ite_eq_left halted] at terminal
    exact terminal.1
  · have physical : ∃ base padding right, 0 < padding ∧ c = (issued cells (words s.pc).1 (words s.pc).2
        base padding s.regs right).toConfig :=
      by simpa only [ite_eq_right halted] using represented.2.2
    obtain ⟨base, padding, right, paddingPositive, rfl⟩ := physical
    exact issued_active (cells := cells) _ _ _ _ _ _

private theorem partial_of_steps {start target : Config N} {steps : Nat}
    (active : ¬start.IsHalted) (finishActive : ¬target.IsHalted)
    (run : machine.steps steps start = target) :
    OpenTuring.PartialRun.advance (runningStep machine) start steps = some target := by
  have execution := advance_to_active machine active (by rw [run]; exact finishActive)
  simpa only [run] using execution

include h cells_length in
private theorem finish_step (program : Program (Fin (p + 1)) Label) (words : Label → Fin N × Nat)
    (mask : Label → Fin (p + 1) → Bool) (next : Label) (registers : Fin (p + 1) → Nat)
    (postMask : Fin (p + 1) → Bool) (postSupported : Supported postMask registers)
    (nextSupported : Supported (mask next) registers) (ghost : registers (ghostRegister p) = 1)
    (state : Fin N) (address : Nat) (base : Int) (padding : Nat) (right : List Bool)
    (paddingPositive : 0 < padding) (route : Route (p + 1) w machine cells) (checked : checkRoute (machine := machine) (cells := cells) hw widthPositive postMask state ⟨0, widthPositive⟩ address (finish program words next) route = true)
    (start : Config N) (active : ¬start.IsHalted)
    (arithmetic : ∃ k, 0 < k ∧ machine.steps k start =
      (entry cells state ⟨0, widthPositive⟩ address base padding registers right).toConfig) :
    ReachesFrame (runningStep machine) (frame machine cells program words mask) start ⟨next, registers⟩ := by
  have routed := route_sound widthPositive h cells_length postMask route state ⟨0, widthPositive⟩ address (finish program words next)
    checked registers postSupported ghost base padding right
  obtain ⟨first, positive, arithmeticRun⟩ := arithmetic
  by_cases terminal : program next = .halt
  · have halting : machine.HaltsFrom (entry cells state ⟨0, widthPositive⟩ address base padding registers right).toConfig := by
      simpa only [finish, terminal, ite_eq_left, RouteResult, FileRouteResult] using routed
    refine ⟨first, (entry cells state ⟨0, widthPositive⟩ address base padding registers right).toConfig, positive,
      partial_of_steps active (entry_active (cells := cells) _ _ _ _ _ _ _) arithmeticRun, ?_⟩
    refine ⟨nextSupported, ghost, ?_⟩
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
    refine ⟨nextSupported, ghost, ?_⟩
    simp only [terminal, ite_false]
    exact ⟨base, padding, right, paddingPositive, rfl⟩

include h cells_length in
/-- No physical halt is needed at the installation cut. -/
theorem decoderSteps {program : Program (Fin (p + 1)) Label}
    {words : Label → Fin N × Nat} {mask : Label → Fin (p + 1) → Bool}
    (wired : Wiring machine cells hw success widthPositive program words mask) :
    DecoderStepSoundness (accepts program)
      (runningStep machine) (frame machine cells program words mask) where
  increment := by
    intro s c register next represented accepted
    obtain ⟨instruction, selected⟩ := accepted
    have active := frame_active represented
    have supported := represented.1
    have ghost := represented.2.1
    have physical : ∃ base padding right, 0 < padding ∧ c = (issued cells (words s.pc).1 (words s.pc).2
        base padding s.regs right).toConfig := by
      simpa only [instruction, reduceCtorEq, ite_false] using represented.2.2
    obtain ⟨base, padding, right, paddingPositive, rfl⟩ := physical
    have selector : (words s.pc).1 = hw.chainI (register.val + 2) := by
      simpa only [SelectorCorrect, instruction] using wired.selectors s.pc
    have post := supported.update_true register (s.regs register + 1)
    have inclusion : MaskLe (OpenTuring.Store.set (mask s.pc) register true) (mask next) := by
      simpa only [instruction, Instruction.Supports] using wired.supports s.pc
    obtain ⟨route, checked⟩ := wired.increment s.pc register next instruction
    apply finish_step widthPositive h cells_length program words mask next _ _ post (post.mono inclusion)
      (ghost_update ghost register (of_decide_eq_true selected) (s.regs register + 1))
      success (words s.pc).2 base (padding + 1) right (Nat.zero_lt_succ _) route checked _ active
    simpa only [selector] using increment_issued widthPositive h cells_length s.regs register (of_decide_eq_true selected) (words s.pc).2 base padding right
  decrementZero := by
    intro s c register zero positive represented accepted zeroValue
    obtain ⟨instruction, selected⟩ := accepted
    have active := frame_active represented
    have supported := represented.1
    have ghost := represented.2.1
    have physical : ∃ base padding right, 0 < padding ∧ c = (issued cells (words s.pc).1 (words s.pc).2
        base padding s.regs right).toConfig := by
      simpa only [instruction, reduceCtorEq, ite_false] using represented.2.2
    obtain ⟨base, padding, right, paddingPositive, rfl⟩ := physical
    have selector : (words s.pc).1 = zeroSelector hw register := by
      simpa only [SelectorCorrect, instruction] using wired.selectors s.pc
    have post := supported.remove_zero register zeroValue
    have inclusion : MaskLe (OpenTuring.Store.set (mask s.pc) register false) (mask zero) := by
      have supports := wired.supports s.pc
      rw [instruction] at supports
      exact supports.1
    obtain ⟨route, checked⟩ := wired.decrementZero s.pc register zero positive instruction
    apply finish_step widthPositive h cells_length program words mask zero _ _ post (post.mono inclusion)
      ghost hw.readZero (words s.pc).2 base padding right paddingPositive route checked _ active
    simpa only [selector] using decrement_zero_issued widthPositive h cells_length s.regs register (of_decide_eq_true selected) zeroValue
      (words s.pc).2 base padding right
  decrementPositive := by
    intro s c register zero positive value represented accepted positiveValue
    obtain ⟨instruction, selected⟩ := accepted
    have active := frame_active represented
    have supported := represented.1
    have ghost := represented.2.1
    have physical : ∃ base padding right, 0 < padding ∧ c = (issued cells (words s.pc).1 (words s.pc).2
        base padding s.regs right).toConfig := by
      simpa only [instruction, reduceCtorEq, ite_false] using represented.2.2
    obtain ⟨base, padding, right, paddingPositive, rfl⟩ := physical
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
      (ghost_update ghost register (of_decide_eq_true selected) value)
      success (words s.pc).2 base (padding + 1) right (Nat.zero_lt_succ _) route checked _ active
    simpa only [selector] using decrement_positive_issued widthPositive h cells_length s.regs register (of_decide_eq_true selected) value positiveValue
      (words s.pc).2 base padding right
  jump := by
    intro s c next _ accepted
    have instruction := accepted.1
    have impossible := wired.selectors s.pc
    simp only [SelectorCorrect, instruction] at impossible

include h cells_length in
/-- The terminal routine belongs to original halts, not artificial cuts. -/
theorem decoderSoundness {program : Program (Fin (p + 1)) Label}
    {words : Label → Fin N × Nat} {mask : Label → Fin (p + 1) → Bool}
    (wired : Wiring machine cells hw success widthPositive program words mask) :
    DecoderSoundness (accepts program)
      (runningStep machine) (frame machine cells program words mask) := by
  refine ⟨decoderSteps widthPositive h cells_length wired, ?_⟩
  intro s c represented accepted
  have instruction := accepted.1
  have terminal : ¬c.IsHalted ∧ machine.HaltsFrom c := by
    simpa only [frame, instruction, ite_eq_left] using represented.2.2
  exact (haltsFrom_iff_partial machine c terminal.1).mp terminal.2

omit [DecidableEq Label] in
/-- Every defined transition of the cut program selects a present block. -/
theorem checked_defined (program : Program (Fin (p + 1)) Label) (s t : State (Fin (p + 1)) Label)
    (transition : step (cutProgram program) s = some t) :
    accepts program s.pc ((cutProgram program) s.pc) :=
  checked_guardRegisters transition

include h cells_length in
/-- Lift every finite run that stops before selecting the absent outer block. -/
theorem forwardSimulation {program : Program (Fin (p + 1)) Label}
    {words : Label → Fin N × Nat} {mask : Label → Fin (p + 1) → Bool}
    (wired : Wiring machine cells hw success widthPositive program words mask) :
    OpenTuring.Machine.Simulation.ForwardSimulation (step (cutProgram program))
      (runningStep machine) (frame machine cells program words mask) :=
  (decoderSteps widthPositive h cells_length wired).forwardSimulation (cutProgram program) (checked_defined program)

include h cells_length in
theorem lift_finite {program : Program (Fin (p + 1)) Label}
    {words : Label → Fin N × Nat} {mask : Label → Fin (p + 1) → Bool}
    (wired : Wiring machine cells hw success widthPositive program words mask) {s t : State (Fin (p + 1)) Label} {c : Config N}
    (represented : frame machine cells program words mask s c)
    (run : ∃ n, OpenTuring.PartialRun.advance (step (cutProgram program)) s n = some t) :
    ∃ d, machine.Reaches c d ∧ frame machine cells program words mask t d := by
  obtain ⟨n, run⟩ := run
  obtain ⟨k, d, _, physical, related⟩ := (forwardSimulation widthPositive h cells_length wired).lift_run represented run
  exact ⟨d, reaches_of_advance machine physical, related⟩


end OpenTuring.RegisterMachine.UnaryController.Prefix
