module

public import NFCS149.Hardware
public import OpenTuring.RegisterMachine.Tape.ControllerHandoff

/-! The literal success port turns on two marks before it starts scanning.
The shared file and store laws allow any register values and controller tail. -/

@[expose] public section
namespace NFCS149.Arithmetic

open OpenTuring.Machine.Binary.Terminal
open OpenTuring.RegisterMachine.UnaryDecoder
export NativeHandoff (capFrame)
export ControllerHandoff (controllerFrame)

/-- One left step followed by one right step enters the scanner. -/
theorem success_handoff (L R : List Bool) (head : Int) :
    machine.zsteps 2 ⟨some 31, head, ⟨true :: L, true, R⟩⟩ =
      ⟨some 25, head, ⟨true :: L, true, R⟩⟩ :=
  ControllerHandoff.turn_left_right (M := machine) success_handoff_rows.2 rfl L R head

theorem handoff : ControllerHandoff machine hardware 25 2 where
  chains := hardware_chains_checked
  core := hardware_core_checked
  turn := success_handoff
  scan := rfl
  scanZero := zero_handoff_rows.2

-- Specialize the shared file theorems without restating their frame equations.
theorem success_to_controller : type_of% handoff.success_to_controller := handoff.success_to_controller
theorem zero_to_controller : type_of% handoff.zero_to_controller := handoff.zero_to_controller
theorem increment : type_of% handoff.increment := handoff.increment
theorem decrement_positive : type_of% handoff.decrement_positive := handoff.decrement_positive

/-- A zero test preserves the complete register file, padding and controller
cells and reaches the zero return state. -/
theorem decrement_zero (pre post : List Nat) (padding : Nat)
    (cur : Bool) (right : List Bool) (cap : Int) (index : pre.length + 2 ≤ 9) :
    ∃ k : Nat, 0 < k ∧
      machine.steps k
        (capFrame (hardware.chainD (pre.length + 2)) cap padding
          (pre ++ 0 :: post) (cur :: right)).toConfig =
        (controllerFrame 26 (cap + 1) padding
          (pre ++ 0 :: post) cur right).toConfig :=
  handoff.decrement_zero pre post padding cur right cap index

/-- Literal increment selector for a physical register number. -/
def incrementState (register : Fin 8) : Fin 149 := ⟨register.val + 8, by omega⟩

/-- Literal decrement selector for a physical register number. -/
def decrementState (register : Fin 8) : Fin 149 := ⟨register.val + 17, by omega⟩

theorem chainI_register (register : Fin 8) :
    hardware.chainI (register.val + 2) = incrementState register := by
  simp only [hardware, incrementState]
  split
  · rfl
  · exfalso; rename_i h; apply h; constructor <;> omega

theorem chainD_register (register : Fin 8) :
    hardware.chainD (register.val + 2) = decrementState register := by
  simp only [hardware, decrementState]
  split
  · rfl
  · exfalso; rename_i h; apply h; constructor <;> omega

/-- Store-level increment, in physical register order, with no bounds on values. -/
theorem increment_store (registers : Fin 8 → Nat) (register : Fin 8)
    (padding : Nat) (cur : Bool) (right : List Bool) (cap : Int) :
    ∃ k : Nat, 0 < k ∧
      machine.steps k
        (capFrame (incrementState register) cap padding
          (List.ofFn registers) (cur :: right)).toConfig =
        (controllerFrame 25 (cap + 1) (padding + 1)
          (List.ofFn (OpenTuring.Store.set registers register (registers register + 1)))
          cur right).toConfig := by
  simpa only [chainI_register] using
    handoff.increment_store registers register padding cur right cap

/-- Store-level positive decrement in physical register order. -/
theorem decrement_positive_store (registers : Fin 8 → Nat) (register : Fin 8)
    (value padding : Nat) (positive : registers register = value + 1)
    (cur : Bool) (right : List Bool) (cap : Int) :
    ∃ k : Nat, 0 < k ∧
      machine.steps k
        (capFrame (decrementState register) cap padding
          (List.ofFn registers) (cur :: right)).toConfig =
        (controllerFrame 25 (cap + 1) (padding + 1)
          (List.ofFn (OpenTuring.Store.set registers register value)) cur right).toConfig := by
  simpa only [chainD_register] using
    handoff.decrement_positive_store registers register value padding positive cur right cap

/-- Store-level zero test in physical register order. -/
theorem decrement_zero_store (registers : Fin 8 → Nat) (register : Fin 8)
    (padding : Nat) (zero : registers register = 0)
    (cur : Bool) (right : List Bool) (cap : Int) :
    ∃ k : Nat, 0 < k ∧
      machine.steps k
        (capFrame (decrementState register) cap padding
          (List.ofFn registers) (cur :: right)).toConfig =
        (controllerFrame 26 (cap + 1) padding (List.ofFn registers) cur right).toConfig := by
  simpa only [chainD_register, show hardware.readZero = 26 from rfl] using
    handoff.decrement_zero_store registers register padding zero cur right cap

end NFCS149.Arithmetic
