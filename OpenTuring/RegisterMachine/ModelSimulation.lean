module

public import OpenTuring.RegisterMachine.ModelSimulation.Forward
public import OpenTuring.RegisterMachine.ModelTransfer
public import OpenTuring.Arithmetic.Model.BinaryHistory.Progress

/-! Definable segment simulations of register machines in PA models.

The frame is a relation, so an implementation may retain padding, exterior
tape, support invariants, or an active terminal continuation. Strict physical
progress makes reverse simulation valid even for nonstandard coded histories.
-/

@[expose] public section
namespace OpenTuring.RegisterMachine.ModelSimulation

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.RegisterMachine.ModelDefinability
open OpenTuring.RegisterMachine.ModelTransfer
open OpenTuring.Machine.Binary.Terminal

variable {A : Type} [L_arith.Structure A] {R P N : Nat}

structure SegmentSimulation (program : Program (Fin R) (Fin P)) (machine : TM N)
    (frame : ArithRMState A R P → A → Prop) : Prop where
  defined : Definable2 A (EncodedFrame frame)
  active : ∀ {s z}, frame s z → cFstA A z ≠ zeroA A
  step : ∀ {s t z}, frame s z → program s.pc ≠ .halt → ArithRMStep A program s t →
    ∃ z', ArithReachPos A machine z z' ∧ frame t z'
  halt : ∀ {s z}, frame s z → program s.pc = .halt → ArithHaltsFrom A machine z

variable (hPA : A ⊨ PA)
include hPA

theorem step_exists (program : Program (Fin R) (Fin P)) (s : ArithRMState A R P) :
    ∃ t, ArithRMStep A program s t := by
  unfold ArithRMStep
  cases program s.pc with
  | halt => exact ⟨s, rfl⟩
  | jmp target => exact ⟨⟨target, s.regs⟩, rfl⟩
  | inc r target => exact ⟨⟨target, OpenTuring.Store.set s.regs r (succA A (s.regs r))⟩, rfl⟩
  | decNZ r zero positive =>
      rcases pa_cases hPA (s.regs r) with hz | ⟨value, hv⟩
      · exact ⟨⟨zero, s.regs⟩, Or.inl ⟨hz, rfl⟩⟩
      · exact ⟨⟨positive, OpenTuring.Store.set s.regs r value⟩, Or.inr ⟨value, hv, rfl⟩⟩

variable {program : Program (Fin R) (Fin P)} {machine : TM N}
variable {frame : ArithRMState A R P → A → Prop}

/-- Lift a coded register halting history through a definable relational frame. -/
theorem SegmentSimulation.halts_of_register_halts
    (simulation : SegmentSimulation program machine frame)
    {s₀ : ArithRMState A R P} {z₀ : A} (represented : frame s₀ z₀)
    (halting : ArithRMHalts A program s₀) : ArithHaltsFrom A machine z₀ := by
  apply OpenTuring.RegisterMachine.ModelSimulation.halts_of_register_halts hPA simulation.defined _ simulation.halt represented halting
  intro s t z physical stopped edge
  obtain ⟨z', ⟨middle, moved, rest⟩, nextFrame⟩ := simulation.step physical stopped edge
  exact ⟨z', arithReach_trans hPA (arithReach_single hPA moved) rest, nextFrame⟩

/-- Reflect a physical halting history by induction on its remaining model-valued time. -/
theorem SegmentSimulation.register_halts_of_halts
    (simulation : SegmentSimulation program machine frame)
    {s₀ : ArithRMState A R P} {z₀ : A} (represented : frame s₀ z₀)
    (halting : ArithHaltsFrom A machine z₀) : ArithRMHalts A program s₀ := by
  obtain ⟨terminal, ⟨k, a, b, trace⟩, stopped⟩ := halting
  let predicate : A → Prop := fun d =>
    ∀ w : A, addA A (cFstA A w) d = k →
      EncodedFrame frame (cSndA A w) (betaA A a b (cFstA A w)) →
      ArithRMHaltsCode A program (cSndA A w)
  have predicateDefined : Definable1 A predicate := by
    refine Definable1.all ?_
    have fi := pa_definableFun1_cFst hPA
    have fu := pa_definableFun1_cSnd hPA
    have betaDefined := (DefinableFun1.beta hPA a b).comp fi
    exact (Definable2.eq_fun2
      (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.comp_right fi) DefinableFun2.fst)
      (DefinableFun2.const k)).imp
      ((Definable2.of_right (Definable1.comp2 simulation.defined fu betaDefined)).imp
        (Definable2.of_right
          (Definable1.comp_fun (pa_definable1_arithRMHaltsCode hPA program) fu)))
  have all : ∀ d, predicate d := by
    refine pa_strong_induction hPA predicateDefined ?_
    rintro d ih w budget ⟨s, encoded, physical⟩
    rw [encoded]
    by_cases stoppedHere : program s.pc = .halt
    · exact ⟨s, rfl, arithRMHalts_refl hPA program s stoppedHere⟩
    · obtain ⟨s', edge⟩ := step_exists hPA program s
      obtain ⟨z', reached, nextFrame⟩ := simulation.step physical stoppedHere edge
      obtain ⟨elapsed, remaining, nextBudget, nextAt, smaller⟩ :=
        arithReachesA_advance_pos hPA trace stopped budget reached (simulation.active nextFrame)
      let next := cPairA A (addA A (cFstA A w) elapsed) (encodeRMStateA A s')
      have nextTime : cFstA A next = addA A (cFstA A w) elapsed := by
        simp only [next, cFstA, pa_cUnpair_cPair hPA]
      have nextState : cSndA A next = encodeRMStateA A s' := by
        simp only [next, cSndA, pa_cUnpair_cPair hPA]
      obtain ⟨s'', same, haltsNext⟩ := ih remaining smaller next
        (by rwa [nextTime])
        (by rw [nextTime, nextState, nextAt]; exact ⟨s', rfl, nextFrame⟩)
      rw [nextState] at same
      rw [← pa_encodeRMState_inj hPA same] at haltsNext
      exact ⟨s, rfl, arithRMHalts_of_step hPA program edge haltsNext⟩
  let initial := cPairA A (zeroA A) (encodeRMStateA A s₀)
  have initialTime : cFstA A initial = zeroA A := by
    simp only [initial, cFstA, pa_cUnpair_cPair hPA]
  have initialState : cSndA A initial = encodeRMStateA A s₀ := by
    simp only [initial, cSndA, pa_cUnpair_cPair hPA]
  obtain ⟨s', same, haltsInitial⟩ := all k initial
    (by rw [initialTime, pa_zero_add hPA])
    (by rw [initialTime, initialState, trace.1]; exact ⟨s₀, rfl, represented⟩)
  rw [initialState] at same
  rw [pa_encodeRMState_inj hPA same]
  exact haltsInitial

theorem SegmentSimulation.halts_iff (simulation : SegmentSimulation program machine frame)
    {s : ArithRMState A R P} {z : A} (represented : frame s z) :
    ArithHaltsFrom A machine z ↔ ArithRMHalts A program s :=
  ⟨simulation.register_halts_of_halts hPA represented,
    simulation.halts_of_register_halts hPA represented⟩

end OpenTuring.RegisterMachine.ModelSimulation
