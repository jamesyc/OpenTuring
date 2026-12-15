module

public import NFCS149.Hardware
public import OpenTuring.RegisterMachine.Tape.UnaryLocalArithmetic
public import OpenTuring.Arithmetic.Model.BinaryHistory.Continuation

/-! Actual unary hardware over arbitrary PA models.
The local arithmetic core is reused independently of the optimized two-step
success handoff. Model-valued padding and all register lengths are unrestricted.
-/

@[expose] public section
namespace NFCS149.ModelArithmetic

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.RegisterMachine.UnaryDecoder
open OpenTuring.RegisterMachine.UnaryDecoder.LocalArithmetic
open OpenTuring.Machine.Binary.Terminal

variable {A : Type} [L_arith.Structure A]

theorem core_checked : hardware.CoreChecked machine.trans Transition.go :=
  hardware_core_checked

/-- The scan has reached controller cell zero; the left side includes its cap. -/
noncomputable def controllerCode (state : Fin 149) (registers : List A) (padding right : A) : A :=
  cfgRC A state (onesCodeA A (succA A padding)
    (mulA A (ofNatA A 4) (fileCodeA A registers (zeroA A)))) right

variable (hPA : A ⊨ PA)
include hPA

private theorem twice_four (file : A) :
    mulA A (ofNatA A 2) (mulA A (ofNatA A 4) file) = mulA A (ofNatA A 8) file := by
  rw [← pa_mul_assoc hPA, pa_ofNat_mul hPA]

/-- The actual states31→28→25 preserve both adjacent marked cells. -/
theorem success_handoff (file right : A) :
    ArithReach A machine
      (cfgRC A (31 : Fin 149) (addA A (ofNatA A 1) (mulA A (ofNatA A 8) file))
        (addA A (ofNatA A 1) (mulA A (ofNatA A 2) right)))
      (cfgRC A (25 : Fin 149) (addA A (ofNatA A 1) (mulA A (ofNatA A 8) file))
        (addA A (ofNatA A 1) (mulA A (ofNatA A 2) right))) := by
  have left := arithStepA_cfgRC_L hPA (b := true) (c := true) (w := true)
    (L' := mulA A (ofNatA A 4) file) (R := right)
    (show machine.trans 31 true = .go true .left 28 from rfl)
  have back := arithStepA_cfgRC_R hPA (b := true) (w := true)
    (L := mulA A (ofNatA A 4) file)
    (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) right))
    (show machine.trans 28 true = .go true .right 25 from rfl)
  simpa only [↓reduceIte, twice_four hPA] using
    arithReach_trans hPA (arithReach_single hPA left) (arithReach_single hPA back)

theorem success_to_controller (registers : List A) (padding right : A) :
    ArithReach A machine (successCode (31 : Fin 149) registers (onesCodeA A (succA A padding) right))
      (controllerCode 25 registers (succA A padding) right) := by
  let file := fileCodeA A registers (zeroA A)
  have handoff := success_handoff hPA file (onesCodeA A padding right)
  rw [← onesCodeA_succ_left hPA] at handoff
  have scan := arith_scanRight_ones hPA machine 25 rfl (succA A padding)
    (addA A (ofNatA A 1) (mulA A (ofNatA A 8) file)) right
  have exit : onesCodeA A (succA A padding)
      (addA A (ofNatA A 1) (mulA A (ofNatA A 8) file)) =
      onesCodeA A (succA A (succA A padding)) (mulA A (ofNatA A 4) file) := by
    rw [← twice_four hPA, ← onesCodeA_succ_right hPA]
  rw [exit] at scan
  exact arithReach_trans hPA handoff scan

theorem zero_to_controller (registers : List A) (padding right : A) :
    ArithReach A machine (zeroCode (26 : Fin 149) registers (onesCodeA A (succA A padding) right))
      (controllerCode 26 registers padding right) :=
  arith_scanRight_ones hPA machine 26 rfl (succA A padding) _ right

/-- Increment any selected block and return to the controller with extended padding. -/
theorem increment (pre post : List A) (value padding right : A) (bound : pre.length + 2 ≤ 9) :
    ArithReach A machine
      (capCode (hardware.chainI (pre.length + 2)) (pre ++ value :: post) padding right)
      (controllerCode 25 (pre ++ succA A value :: post) (succA A padding) right) := by
  have selected := select hPA machine hardware.chainI 9
    (fun j lower upper => (selector_rows j lower upper).1)
    (fun j lower upper => (selector_rows j lower upper).2.1) pre post value padding right bound
  have changed := LocalArithmetic.increment hPA machine hardware core_checked pre post value
    (onesCodeA A (succA A padding) right)
  exact arithReach_trans hPA selected
    (arithReach_trans hPA changed (success_to_controller hPA _ padding right))

theorem decrement_positive (pre post : List A) (value padding right : A) (bound : pre.length + 2 ≤ 9) :
    ArithReach A machine
      (capCode (hardware.chainD (pre.length + 2)) (pre ++ succA A value :: post) padding right)
      (controllerCode 25 (pre ++ value :: post) (succA A padding) right) := by
  have selected := select hPA machine hardware.chainD 9
    (fun j lower upper => (selector_rows j lower upper).2.2.1)
    (fun j lower upper => (selector_rows j lower upper).2.2.2) pre post (succA A value) padding right bound
  have changed := LocalArithmetic.decrement_positive hPA machine hardware core_checked pre post value
    (onesCodeA A (succA A padding) right)
  exact arithReach_trans hPA selected
    (arithReach_trans hPA changed (success_to_controller hPA _ padding right))

theorem decrement_zero (pre post : List A) (padding right : A) (bound : pre.length + 2 ≤ 9) :
    ArithReach A machine
      (capCode (hardware.chainD (pre.length + 2)) (pre ++ zeroA A :: post) padding right)
      (controllerCode 26 (pre ++ zeroA A :: post) padding right) := by
  have selected := select hPA machine hardware.chainD 9
    (fun j lower upper => (selector_rows j lower upper).2.2.1)
    (fun j lower upper => (selector_rows j lower upper).2.2.2) pre post (zeroA A) padding right bound
  have changed := LocalArithmetic.decrement_zero hPA machine hardware core_checked pre post
    (onesCodeA A (succA A padding) right)
  exact arithReach_trans hPA selected
    (arithReach_trans hPA changed (zero_to_controller hPA _ padding right))

end NFCS149.ModelArithmetic
