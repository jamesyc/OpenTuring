module

public import OpenTuring.RegisterMachine.Decoder
public import OpenTuring.Machine.Simulation

@[expose] public section

namespace OpenTuring.RegisterMachine

variable {Reg : Type u} {Label : Type v} {Q : Type w} {Payload : Type x}

variable {C : Type y}

/-- Run a positive number of target transitions to a specified register frame. -/
def ReachesFrame (target : C → Option C) (frame : State Reg Label → C → Prop)
    (c : C) (finish : State Reg Label) : Prop :=
  ∃ n d, 0 < n ∧ OpenTuring.PartialRun.advance target c n = some d ∧ frame finish d

/-- Soundness of the physical routines used by the decoder. The decrement
routines receive the concrete register value for their respective branches. -/
structure DecoderSoundness [DecidableEq Reg]
    (accepts : Label → Instruction Reg Label → Prop) (target : C → Option C)
    (frame : State Reg Label → C → Prop) : Prop where
  increment : ∀ {s c r next}, frame s c → accepts s.pc (.inc r next) →
    ReachesFrame target frame c ⟨next, Store.set s.regs r (s.regs r + 1)⟩
  decrementZero : ∀ {s c r zero positive}, frame s c →
    accepts s.pc (.decNZ r zero positive) → s.regs r = 0 →
    ReachesFrame target frame c ⟨zero, s.regs⟩
  decrementPositive : ∀ {s c r zero positive n}, frame s c →
    accepts s.pc (.decNZ r zero positive) → s.regs r = n + 1 →
    ReachesFrame target frame c ⟨positive, Store.set s.regs r n⟩
  jump : ∀ {s c next}, frame s c → accepts s.pc (.jmp next) →
    ReachesFrame target frame c ⟨next, s.regs⟩
  halt : ∀ {s c}, frame s c → accepts s.pc .halt →
    OpenTuring.PartialRun.Halts target c

/-- A live-site certificate and sound physical routines give positive-step
simulation on the frames represented by checked sites. -/
theorem DecoderSoundness.segmentSimulation [DecidableEq Reg]
    {accepts : Label → Instruction Reg Label → Prop} (program : Program Reg Label)
    (live : Label → Prop) {target : C → Option C} {frame : State Reg Label → C → Prop}
    (checked : ∀ pc, live pc → accepts pc (program pc))
    (preserved : ∀ {s t}, live s.pc → step program s = some t → live t.pc)
    (sound : DecoderSoundness accepts target frame) :
    OpenTuring.Machine.Simulation.SegmentSimulation (step program) target
      (fun s c => live s.pc ∧ frame s c) := by
  constructor
  · intro s c hs stopped
    have site := checked s.pc hs.1
    cases h : program s.pc with
    | halt => exact sound.halt hs.2 (h ▸ site)
    | inc | jmp => simp [step, h] at stopped
    | decNZ r zero positive => cases hv : s.regs r <;> simp [step, h, hv] at stopped
  · intro s t c hs next
    have site := checked s.pc hs.1
    have stay := preserved hs.1 next
    have reached : ReachesFrame target frame c t := by
      cases h : program s.pc with
      | halt => simp [step, h] at next
      | inc r label =>
        obtain rfl := Option.some.inj (by simpa only [step, h] using next)
        exact sound.increment hs.2 (h ▸ site)
      | jmp label =>
        obtain rfl := Option.some.inj (by simpa only [step, h] using next)
        exact sound.jump hs.2 (h ▸ site)
      | decNZ r zero positive =>
        cases hv : s.regs r with
        | zero =>
          obtain rfl := Option.some.inj (by simpa only [step, h, hv] using next)
          exact sound.decrementZero hs.2 (h ▸ site) hv
        | succ n =>
          obtain rfl := Option.some.inj (by simpa only [step, h, hv] using next)
          exact sound.decrementPositive hs.2 (h ▸ site) hv
    obtain ⟨n, d, pos, run, represented⟩ := reached
    exact ⟨n, d, pos, run, stay, represented⟩

/-- Soundness for the Boolean decoder interface. -/
abbrev DecoderChecks.Sound [DecidableEq Q] [DecidableEq Reg]
    (d : DecoderChecks Reg Label Q Payload) (target : C → Option C)
    (frame : State Reg Label → C → Prop) :=
  DecoderSoundness (fun pc instr => d.checkInstruction pc instr = true) target frame

theorem DecoderChecks.segmentSimulation [DecidableEq Q] [DecidableEq Reg]
    (d : DecoderChecks Reg Label Q Payload) (program : Program Reg Label)
    (live : Label → Bool) {target : C → Option C} {frame : State Reg Label → C → Prop}
    (checked : ∀ pc, d.checkLiveSite program live pc = true) (sound : d.Sound target frame) :
    OpenTuring.Machine.Simulation.SegmentSimulation (step program) target
      (fun s c => live s.pc = true ∧ frame s c) := by
  have site (pc) (active : live pc = true) :
      successorsLive live (program pc) = true ∧ d.checkInstruction pc (program pc) = true := by
    simpa only [checkLiveSite, active, ite_true, Bool.and_eq_true] using checked pc
  exact sound.segmentSimulation program (fun pc => live pc = true)
    (fun pc active => (site pc active).2)
    (fun {s _} active next => step_preserves_live program live (site s.pc active).1 next)

end OpenTuring.RegisterMachine
