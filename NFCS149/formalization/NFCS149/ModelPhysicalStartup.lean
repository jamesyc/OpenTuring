module

public import NFCS149.PhysicalStartup
public import NFCS149.Controller.ModelSimulation
public import OpenTuring.RegisterMachine.Tape.UnaryLocalNative

/-! Literal blank-start arithmetic calibration through the exceptional startup.

The proved native startup is finite, although enormous. It transfers to every
PA model using the shared numeral-embedding theorem. All histories after the
ordinary epoch remain unrestricted internal histories of that same model.
-/

@[expose] public section
namespace NFCS149.ModelPhysicalStartup

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.Arithmetic.Model.BinaryHistory.ArithBoot
open OpenTuring.RegisterMachine
open OpenTuring.RegisterMachine.UnaryDecoder
open OpenTuring.RegisterMachine.UnaryDecoder.LocalArithmetic
open OpenTuring.Machine.Binary.Terminal
open OpenTuring.Encoding.Bits
open NFCS149.RegisterProgram NFCS149.RegisterMacros
open NFCS149.Controller.Certificate

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem issued_ofNat (state : Fin 149) (address : Nat) (base : Int)
    (padding : Nat) (registers : Fin 8 → Nat) (right : List Bool) :
    ofNatA A (zConfigToNat (Controller.issued state address base padding registers right)) =
      Controller.Model.issued state address (ofNatA A padding)
        (fun r => ofNatA A (registers r)) (ofNatA A (bits right)) := by
  have native := capCode_ofNat hPA state (base - 1) (List.ofFn registers) padding
    (Controller.cells address ++ right)
  have file : List.ofFn (fun r => ofNatA A (registers r)) =
      (List.ofFn registers).map (ofNatA A) := (List.map_ofFn).symm
  simpa only [Controller.issued, OpenTuring.RegisterMachine.UnaryController.issued,
    OpenTuring.RegisterMachine.UnaryController.fileIssued, Arithmetic.capFrame, Controller.Model.issued,
    file, listCodeA_ofNat hPA, ← bits_append] using native

/-- The actual blank tape reaches a supported ordinary eight-register frame
in every PA model, including the absent-W installation and cold-stack drain. -/
theorem blank_to_epoch : ∃ padding right : A,
    ArithReach A machine (initZConfigA A)
      (Controller.Model.issued (word (label 8)).1 (word (label 8)).2 padding
        (fun r => ofNatA A (PhysicalStartup.epochStore r)) right) ∧
    Controller.Model.frame program word mask right
      (ArithRMState.ofNat A ⟨label 8, PhysicalStartup.epochStore⟩)
      (Controller.Model.issued (word (label 8)).1 (word (label 8)).2 padding
        (fun r => ofNatA A (PhysicalStartup.epochStore r)) right) := by
  obtain ⟨c, reached, represented⟩ := PhysicalStartup.blank_to_epoch
  have nonterminal : program (label 8) ≠ .halt := by
    rw [MacroCertificate.instruction_8]
    intro impossible
    cases impossible
  have physical : ∃ base padding right,
      c = (Controller.issued (word (label 8)).1 (word (label 8)).2
        base padding PhysicalStartup.epochStore right).toConfig := by
    simpa only [nonterminal, ite_false] using represented.2
  obtain ⟨base, padding, right, rfl⟩ := physical
  have initial : initZConfigA A = ofNatA A (zConfigToNat (ZConfig.init (N := 149))) := by
    rw [zConfigToNat_init]
    simp only [initZConfigA, ← pa_ofNat_cPair hPA]
    rfl
  have internal := reaches_arithReachA hPA (M := machine) (z₁ := ZConfig.init)
    (z₂ := Controller.issued (word (label 8)).1 (word (label 8)).2
      base padding PhysicalStartup.epochStore right)
    (by rw [ZConfig.init_toConfig]; exact reached)
  rw [← initial, issued_ofNat hPA] at internal
  refine ⟨ofNatA A padding, ofNatA A (bits right), internal, ?_⟩
  refine ⟨?_, ?_⟩
  · intro r absent
    change ofNatA A (PhysicalStartup.epochStore r) = zeroA A
    have value : PhysicalStartup.epochStore r = 0 := represented.1 r absent
    rw [value]
    rfl
  · simp only [ArithRMState.ofNat, nonterminal, ite_false]
    exact ⟨ofNatA A padding, rfl⟩

/-- The literal Σ₁ halting sentence agrees with the initial native register
program in every PA model; neither halting witness is required to be standard. -/
theorem internal_halts_iff_epoch :
    (A ⊨ sigma1Halts machine) ↔
      ArithRMHalts A program (ArithRMState.ofNat A ⟨label 8, PhysicalStartup.epochStore⟩) := by
  obtain ⟨padding, right, startup, represented⟩ := blank_to_epoch hPA
  have continuation := arithHaltsFrom_iff_of_reach hPA startup
  have simulation := Controller.Model.halts_iff hPA wiring represented
  rw [realize_sigma1Halts hPA]
  constructor
  · rintro ⟨k, a, b, terminal, trace, stopped⟩
    exact simulation.mp (continuation.mp ⟨terminal, ⟨k, a, b, trace⟩, stopped⟩)
  · intro halting
    obtain ⟨terminal, ⟨k, a, b, trace⟩, stopped⟩ := continuation.mpr (simulation.mpr halting)
    exact ⟨k, a, b, terminal, trace, stopped⟩

end NFCS149.ModelPhysicalStartup
