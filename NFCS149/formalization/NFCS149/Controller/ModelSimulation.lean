module

public import NFCS149.Controller.ModelRoutes
public import NFCS149.Controller.Simulation
public import OpenTuring.RegisterMachine.ModelSimulation

/-! The actual checked controller simulates its register program inside every
PA model. The right tape exterior is a parameter; padding and register values
may be nonstandard. The finite wiring certificate is shared with the native
simulation rather than reproved in a separate machine representation.
-/

@[expose] public section
namespace NFCS149.Controller.Model

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.RegisterMachine
open OpenTuring.RegisterMachine.ModelDefinability
open OpenTuring.RegisterMachine.ModelSimulation
open OpenTuring.RegisterMachine.UnaryDecoder
open OpenTuring.RegisterMachine.UnaryDecoder.LocalArithmetic

variable {A : Type} [L_arith.Structure A] {P : Nat}

def frame (program : Program (Fin 8) (Fin P)) (words : Fin P → Fin 149 × Nat)
    (mask : Fin P → Fin 8 → Bool) (right : A) (s : ArithRMState A 8 P) (z : A) : Prop :=
  ArithSupported (mask s.pc) s.regs ∧
    if program s.pc = .halt then cFstA A z ≠ zeroA A ∧ ArithHaltsFrom A machine z
    else ∃ padding, z = issued (words s.pc).1 (words s.pc).2 padding s.regs right

variable (hPA : A ⊨ PA)
include hPA

theorem frame_active {program : Program (Fin 8) (Fin P)} {words : Fin P → Fin 149 × Nat}
    {mask : Fin P → Fin 8 → Bool} {right : A} {s : ArithRMState A 8 P} {z : A}
    (represented : frame program words mask right s z) : cFstA A z ≠ zeroA A := by
  by_cases terminal : program s.pc = .halt
  · have atEnd := represented.2
    rw [ite_eq_left terminal] at atEnd
    exact atEnd.1
  · have physical : ∃ padding, z = issued (words s.pc).1 (words s.pc).2 padding s.regs right :=
      by simpa only [ite_eq_right terminal] using represented.2
    obtain ⟨padding, rfl⟩ := physical
    exact issued_active hPA _ _ _ _ _

theorem frame_defined (program : Program (Fin 8) (Fin P)) (words : Fin P → Fin 149 × Nat)
    (mask : Fin P → Fin 8 → Bool) (right : A) :
    Definable2 A (EncodedFrame (frame program words mask right)) := by
  apply encodedFrame_defined hPA
  intro pc
  let regs : A → Fin 8 → A := fun u => unpackFinA A 8 (cSndA A u)
  have coordinates : ∀ r, DefinableFun1 A (fun u => regs u r) := fun r =>
    DefinableFun1.comp (f := fun z => unpackFinA A 8 z r)
      (pa_definableFun1_unpackFinA hPA r) (pa_definableFun1_cSnd hPA)
  have supportedDefined : Definable1 A (fun u => ArithSupported (mask pc) (regs u)) :=
    arithSupported_defined (mask pc) (fun xs => regs (xs 0)) coordinates
  change Definable2 A (fun u z => ArithSupported (mask pc) (regs u) ∧
    if program pc = .halt then cFstA A z ≠ zeroA A ∧ ArithHaltsFrom A machine z
    else ∃ padding, z = issued (words pc).1 (words pc).2 padding (regs u) right)
  apply (Definable2.of_left supportedDefined).and
  by_cases terminal : program pc = .halt
  · simp only [terminal, ite_true]
    have liveDefined : Definable1 A (fun z => cFstA A z ≠ zeroA A) :=
      (Definable1.eq_const_right (pa_definableFun1_cFst hPA)).not
    have haltDefined : Definable1 A (ArithHaltsFrom A machine) :=
      Definable1.ex ((pa_definable2_arithReach hPA machine).and
        (Definable2.of_right (Definable1.eq_const_right (pa_definableFun1_cFst hPA))))
    exact Definable2.of_right
      (p := fun z => cFstA A z ≠ zeroA A ∧ ArithHaltsFrom A machine z)
      (liveDefined.and haltDefined)
  · simp only [terminal, ite_false]
    have fileDefined := pa_definableFun1_fileCode_map hPA (List.finRange 8)
      (fun r u => regs u r) coordinates
    let code : A → A → A := fun u padding =>
      issued (words pc).1 (words pc).2 padding (regs u) right
    have codeDefined : DefinableFun2 A code := by
      dsimp only [code, issued, capCode, cfgRC]
      simp only [List.ofFn_eq_map]
      exact DefinableFun2.app2 (pa_definableFun2_cPair hPA)
        (DefinableFun2.const _)
        (DefinableFun2.app2 (pa_definableFun2_cPair hPA)
          (DefinableFun2.app2 (pa_definableFun2_onesCode hPA) DefinableFun2.snd
            (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const _)
              (DefinableFun2.comp_left fileDefined)))
          (DefinableFun2.const _))
    exact Definable2.of_pair hPA
      (p := fun u z => ∃ padding, z = code u padding)
      (Definable1.ex (Definable2.eq_fun2
        (DefinableFun2.comp_left (pa_definableFun1_cSnd hPA))
        (DefinableFun2.app2 (g := code) codeDefined
          (DefinableFun2.comp_left (pa_definableFun1_cFst hPA)) DefinableFun2.snd)))

private theorem finish_step (program : Program (Fin 8) (Fin P)) (words : Fin P → Fin 149 × Nat)
    (mask : Fin P → Fin 8 → Bool) (next : Fin P) (registers : Fin 8 → A)
    (postMask : Fin 8 → Bool) (postSupported : ArithSupported postMask registers)
    (nextSupported : ArithSupported (mask next) registers)
    (state : Fin 149) (address : Nat) (padding right : A)
    (route : Route) (checked : checkRoute postMask state 0 address (finish program words next) route = true)
    (start : A) (arithmetic : ArithReachPos A machine start
      (entry state 0 address padding registers right)) :
    ∃ z', ArithReachPos A machine start z' ∧ frame program words mask right ⟨next, registers⟩ z' := by
  have routed := route_sound hPA postMask route state 0 address (finish program words next)
    checked registers postSupported padding right
  by_cases terminal : program next = .halt
  · have halting : ArithHaltsFrom A machine (entry state 0 address padding registers right) := by
      simpa only [OpenTuring.RegisterMachine.UnaryController.finish, terminal, ite_true, RouteResult] using routed
    refine ⟨entry state 0 address padding registers right, arithmetic, nextSupported, ?_⟩
    simpa only [terminal, ite_true] using
      (And.intro (entry_active hPA state 0 address padding registers right) halting)
  · have reached : ArithReach A machine (entry state 0 address padding registers right)
        (issued (words next).1 (words next).2 padding registers right) := by
      simpa only [OpenTuring.RegisterMachine.UnaryController.finish, terminal, ite_false, RouteResult] using routed
    refine ⟨issued (words next).1 (words next).2 padding registers right,
      arithReachPos_trans_right hPA arithmetic reached, nextSupported, ?_⟩
    simp only [terminal, ite_false]
    exact ⟨padding, rfl⟩

/-- Each logical step consumes a nonempty physical run in arbitrary model time. -/
theorem step_sound {program : Program (Fin 8) (Fin P)} {words : Fin P → Fin 149 × Nat}
    {mask : Fin P → Fin 8 → Bool} (wired : Wiring program words mask)
    {right : A} {s t : ArithRMState A 8 P} {z : A}
    (represented : frame program words mask right s z) (nonterminal : program s.pc ≠ .halt)
    (edge : ArithRMStep A program s t) :
    ∃ z', ArithReachPos A machine z z' ∧ frame program words mask right t z' := by
  have supported := represented.1
  have nextSupported := arith_support_step hPA program mask wired.supports supported edge
  have physical : ∃ padding, z = issued (words s.pc).1 (words s.pc).2 padding s.regs right :=
    by simpa only [ite_eq_right nonterminal] using represented.2
  obtain ⟨padding, rfl⟩ := physical
  cases instruction : program s.pc with
  | halt => exact (nonterminal instruction).elim
  | jmp target =>
      have impossible := wired.selectors s.pc
      simp only [OpenTuring.RegisterMachine.UnaryController.SelectorCorrect, instruction] at impossible
  | inc register next =>
      simp only [ArithRMStep, instruction] at edge
      subst t
      have selector : (words s.pc).1 = Arithmetic.incrementState register := by
        simpa only [OpenTuring.RegisterMachine.UnaryController.SelectorCorrect, instruction, Arithmetic.chainI_register] using wired.selectors s.pc
      have post := supported.update_true register (succA A (s.regs register))
      obtain ⟨route, checked⟩ := wired.increment s.pc register next instruction
      apply finish_step hPA program words mask next _ _ post nextSupported
        25 (words s.pc).2 (succA A padding) right route checked
      simpa only [selector] using increment_issued hPA s.regs register (words s.pc).2 padding right
  | decNZ register zero positive =>
      have selector : (words s.pc).1 = Arithmetic.decrementState register := by
        simpa only [OpenTuring.RegisterMachine.UnaryController.SelectorCorrect, instruction, OpenTuring.RegisterMachine.UnaryController.zeroSelector, Arithmetic.chainD_register] using wired.selectors s.pc
      simp only [ArithRMStep, instruction] at edge
      rcases edge with ⟨zeroValue, rfl⟩ | ⟨value, positiveValue, rfl⟩
      · have post := supported.remove_zero register zeroValue
        obtain ⟨route, checked⟩ := wired.decrementZero s.pc register zero positive instruction
        apply finish_step hPA program words mask zero _ _ post nextSupported
          26 (words s.pc).2 padding right route checked
        simpa only [selector] using decrement_zero_issued hPA s.regs register zeroValue
          (words s.pc).2 padding right
      · have allowed := supported.allowed_of_ne register (by
          rw [positiveValue]; exact (basicLaws_of_model hPA).succ_ne_zero value)
        have post := supported.update_allowed register value allowed
        obtain ⟨route, checked⟩ :=
          wired.decrementPositive s.pc register zero positive instruction allowed
        apply finish_step hPA program words mask positive _ _ post nextSupported
          25 (words s.pc).2 (succA A padding) right route checked
        simpa only [selector] using decrement_positive_issued hPA s.regs register value positiveValue
          (words s.pc).2 padding right

theorem segmentSimulation {program : Program (Fin 8) (Fin P)}
    {words : Fin P → Fin 149 × Nat} {mask : Fin P → Fin 8 → Bool}
    (wired : Wiring program words mask) (right : A) :
    ModelSimulation.SegmentSimulation program machine (frame program words mask right) where
  defined := frame_defined hPA program words mask right
  active := frame_active hPA
  step := step_sound hPA wired
  halt := by
    intro s z represented terminal
    have atEnd := represented.2
    rw [ite_eq_left terminal] at atEnd
    exact atEnd.2

/-- Complete register/physical calibration of internal halting histories. -/
theorem halts_iff {program : Program (Fin 8) (Fin P)}
    {words : Fin P → Fin 149 × Nat} {mask : Fin P → Fin 8 → Bool}
    (wired : Wiring program words mask) {right : A} {s : ArithRMState A 8 P} {z : A}
    (represented : frame program words mask right s z) :
    ArithHaltsFrom A machine z ↔ ArithRMHalts A program s :=
  (segmentSimulation hPA wired right).halts_iff hPA represented

end NFCS149.Controller.Model
