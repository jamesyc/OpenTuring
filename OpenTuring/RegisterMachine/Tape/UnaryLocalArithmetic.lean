module

public import OpenTuring.RegisterMachine.Tape.UnaryTapeArithmetic
public import OpenTuring.RegisterMachine.Tape.UnaryHardware

/-! Model-valued unary arithmetic with local entry and return boundaries.
The proofs reuse the existing scan, copy, and hole-return contracts. They do
not prescribe a controller or require self-scanning success return states.
-/

@[expose] public section
namespace OpenTuring.RegisterMachine.UnaryDecoder.LocalArithmetic

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.Arithmetic.Model.BinaryHistory.ArithBoot
open OpenTuring.Machine.Binary.Terminal

variable {A : Type} [L_arith.Structure A]

/-- A marked selector cap, above arbitrary model-sized unary padding. -/
noncomputable def capCode {N : Nat} (q : Fin N) (registers : List A) (padding right : A) : A :=
  cfgRC A q (onesCodeA A padding (mulA A (ofNatA A 4) (fileCodeA A registers (zeroA A))))
    (addA A (ofNatA A 1) (mulA A (ofNatA A 2) right))

/-- The first unit of the selected block, with the earlier blocks to its right. -/
noncomputable def selectedCode {N : Nat} (q : Fin N) (pre : List A) (value : A)
    (post : List A) (right : A) : A :=
  cfgRC A q (onesCodeA A value (mulA A (ofNatA A 2) (fileCodeA A post (zeroA A))))
    (addA A (ofNatA A 1) (mulA A (ofNatA A 2)
      (revFileCodeA A pre (mulA A (ofNatA A 4) right))))

/-- The raw success endpoint, before any controller-specific handoff. -/
noncomputable def successCode {N : Nat} (q : Fin N) (registers : List A) (right : A) : A :=
  cfgRC A q (addA A (ofNatA A 1)
    (mulA A (ofNatA A 8) (fileCodeA A registers (zeroA A)))) right

/-- The raw zero endpoint, which preserves the register file. -/
noncomputable def zeroCode {N : Nat} (q : Fin N) (registers : List A) (right : A) : A :=
  cfgRC A q (mulA A (ofNatA A 4) (fileCodeA A registers (zeroA A))) right

variable (hPA : A ⊨ PA)
include hPA

/-- Select the marked block without specifying a controller or its return discipline. -/
theorem select {N : Nat} (M : TM N) (chain : Nat → Fin N) (maxJ : Nat)
    (off : ∀ j, 1 ≤ j → j ≤ maxJ → M.trans (chain j) false = .go false .left (chain (j - 1)))
    (on : ∀ j, 1 ≤ j → j ≤ maxJ → M.trans (chain j) true = .go true .left (chain j))
    (pre post : List A) (value padding right : A) (bound : pre.length + 2 ≤ maxJ) :
    ArithReach A M (capCode (chain (pre.length + 2)) (pre ++ value :: post) padding right)
      (selectedCode (chain 0) pre value post (onesCodeA A (succA A padding) right)) := by
  let file := fileCodeA A (pre ++ value :: post) (zeroA A)
  let tail := onesCodeA A value (mulA A (ofNatA A 2) (fileCodeA A post (zeroA A)))
  let padded := onesCodeA A (succA A padding) right
  have scan := arith_scanLeft_ones hPA M (chain (pre.length + 2))
    (on _ (by omega) bound) padding (mulA A (ofNatA A 4) file) right
  have capStep : ArithStepA A M
      (cfgRC A (chain (pre.length + 2)) (mulA A (ofNatA A 4) file)
        (onesCodeA A padding (addA A (ofNatA A 1) (mulA A (ofNatA A 2) right))))
      (cfgRC A (chain (pre.length + 2)) (mulA A (ofNatA A 2) file)
        (mulA A (ofNatA A 2) padded)) := by
    have edge := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
      (L' := mulA A (ofNatA A 2) file) (R := onesCodeA A padding right)
      (on _ (by omega) bound)
    simpa only [Bool.false_eq_true, ↓reduceIte, pa_ofNat_zero, pa_zero_add hPA,
      pa_two_mul_two hPA, ← onesCodeA_succ_right hPA, onesCodeA_succ_left hPA, padded] using edge
  have fileEq : file = fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2) tail)) := by
    simp only [file, fileCodeA_append, fileCodeA, onesCodeA_succ_left hPA, tail]
  have gateStep : ArithStepA A M
      (cfgRC A (chain (pre.length + 2)) (mulA A (ofNatA A 2) file)
        (mulA A (ofNatA A 2) padded))
      (cfgRC A (chain (pre.length + 1))
        (fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2) tail)))
        (mulA A (ofNatA A 4) padded)) := by
    have edge := arithStepA_cfgRC_L hPA (b := false) (c := false) (w := false)
      (L' := file) (R := padded) (off _ (by omega) bound)
    have index : pre.length + 2 - 1 = pre.length + 1 := by omega
    simpa only [Bool.false_eq_true, ↓reduceIte, pa_ofNat_zero, pa_zero_add hPA,
      pa_two_mul_two hPA, index, fileEq] using edge
  have blocks := arith_chainScan hPA M chain maxJ off on pre (by omega) true tail
    (mulA A (ofNatA A 2) padded)
  simp only [↓reduceIte, pa_two_mul_two hPA] at blocks
  exact arithReach_trans hPA scan
    (arithReach_trans hPA (arithReach_single hPA capStep)
      (arithReach_trans hPA (arithReach_single hPA gateStep) blocks))

variable {N R : Nat} (M : TM N) (hw : UnaryProtocol.Hardware N R)
variable (core : hw.CoreChecked M.trans Transition.go)
include core

/-- The common two-cell success exit, independent of its subsequent controller. -/
theorem finish_success (file right : A) :
    ArithReach A M
      (cfgRC A hw.retS (mulA A (ofNatA A 2) file) (mulA A (ofNatA A 4) right))
      (cfgRC A hw.readSuccess (addA A (ofNatA A 1) (mulA A (ofNatA A 8) file)) right) :=
  arith_finishSuccess hPA core.returnSuccessOff core.gateOff file right

/-- A selected zero block reaches the raw zero return without changing its file. -/
theorem decrement_zero (pre post : List A) (right : A) :
    ArithReach A M (selectedCode hw.delBegin pre (zeroA A) post right)
      (zeroCode hw.readZero (pre ++ zeroA A :: post) right) := by
  let file := fileCodeA A post (zeroA A)
  let before := revFileCodeA A pre (mulA A (ofNatA A 4) right)
  have first := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
    (L' := file) (R := before) core.delBeginOn
  have second := arithStepA_cfgRC_R hPA (b := false) (w := false)
    (L := file) (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) before)) core.delTestOff
  simp only [Bool.false_eq_true, ↓reduceIte, pa_ofNat_zero, pa_zero_add hPA] at first second
  have returned := arith_decZeroReturn hPA M hw.retZ hw.delBegin hw.delTest hw.readZero
    core.returnZeroOff core.returnZeroOn core.delBeginOff core.delBeginOn core.delTestOff
    pre (mulA A (ofNatA A 2) file) right
  have fileEq : fileCodeA A pre (addA A (ofNatA A 1)
      (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) file))) =
      fileCodeA A (pre ++ zeroA A :: post) (zeroA A) := by
    simp only [fileCodeA_append, fileCodeA, onesCodeA_succ_left hPA,
      onesCodeA_zero hPA, file]
  rw [fileEq] at returned
  simpa only [selectedCode, zeroCode, onesCodeA_zero hPA, file, before] using
    arithReach_trans hPA (arithReach_single hPA first)
      (arithReach_trans hPA (arithReach_single hPA second) returned)

/-- A positive selected block decrements and reaches the raw success return. -/
theorem decrement_positive (pre post : List A) (value right : A) :
    ArithReach A M (selectedCode hw.delBegin pre (succA A value) post right)
      (successCode hw.readSuccess (pre ++ value :: post) right) := by
  let remaining := onesCodeA A value (mulA A (ofNatA A 2) (fileCodeA A post (zeroA A)))
  let before := revFileCodeA A pre (mulA A (ofNatA A 4) right)
  let segment : SafeSegA A := .ones (ofNatA A 1) (.revFile pre .nil)
  have first := arithStepA_cfgRC_L hPA (b := true) (c := true) (w := true)
    (L' := remaining) (R := before) core.delBeginOn
  have second := arithStepA_cfgRC_R hPA (b := true) (w := false)
    (L := remaining) (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) before)) core.delTestOn
  simp only [Bool.false_eq_true, ↓reduceIte, pa_ofNat_zero, pa_zero_add hPA] at first second
  have beginning : ArithReach A M (selectedCode hw.delBegin pre (succA A value) post right)
      (cfgRC A hw.retS (mulA A (ofNatA A 2) remaining)
        (segment.revCode A (mulA A (ofNatA A 4) right))) := by
    simpa only [selectedCode, onesCodeA_succ_left hPA, segment, SafeSegA.revCode,
      pa_ofNat_succ, pa_ofNat_zero, onesCodeA_zero hPA, before, remaining] using
      arithReach_trans hPA (arithReach_single hPA first) (arithReach_single hPA second)
  have bubble := arith_bubbleZeroRight_safeSeg hPA M hw.retS hw.gateArith hw.copy1 hw.delTest
    core.returnSuccessOff core.returnSuccessOn core.gateOn core.copy1Off core.delTestOn
    segment remaining (mulA A (ofNatA A 4) right)
  have fileEq : segment.fwdCode A remaining = fileCodeA A (pre ++ value :: post) (zeroA A) := by
    simp only [segment, SafeSegA.fwdCode, pa_ofNat_succ, pa_ofNat_zero,
      onesCodeA_succ_left hPA, onesCodeA_zero hPA, fileCodeA_append, fileCodeA, remaining]
  rw [fileEq] at bubble
  exact arithReach_trans hPA beginning
    (arithReach_trans hPA bubble (finish_success hPA M hw core _ right))

/-- Increment a selected block, copying its later blocks before returning. -/
theorem increment (pre post : List A) (value right : A) :
    ArithReach A M (selectedCode hw.copy0 pre value post right)
      (successCode hw.readSuccess (pre ++ succA A value :: post) right) := by
  let file := fileCodeA A post (zeroA A)
  let before := revFileCodeA A pre (mulA A (ofNatA A 4) right)
  let segment : SafeSegA A := .ones (succA A value) (.revFile pre .nil)
  have scan := arith_scanLeft_ones hPA M hw.copy0 core.copy0On value
    (mulA A (ofNatA A 2) file) before
  have extra : ArithStepA A M
      (cfgRC A hw.copy0 (mulA A (ofNatA A 2) file)
        (onesCodeA A value (addA A (ofNatA A 1) (mulA A (ofNatA A 2) before))))
      (cfgRC A hw.copy0 file (mulA A (ofNatA A 2) (onesCodeA A (succA A value) before))) := by
    have edge := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
      (L' := file) (R := onesCodeA A value before) core.copy0On
    simpa only [Bool.false_eq_true, ↓reduceIte, pa_ofNat_zero, pa_zero_add hPA,
      ← onesCodeA_succ_right hPA, onesCodeA_succ_left hPA] using edge
  have written := step_left hPA core.copy0Off file (onesCodeA A (succA A value) before)
  simp only [Bool.false_eq_true, ↓reduceIte, pa_ofNat_zero, pa_zero_add hPA] at written
  have copy := arith_copyShiftAndReturn hPA M hw.copy0 hw.copy1 hw.delTest hw.retS
    hw.gateArith hw.readSuccess core.copy0Off core.copy0On core.copy1Off core.copy1On
    core.delTestOn core.returnSuccessOff core.returnSuccessOn core.gateOff core.gateOn
    post segment right
  have fileEq : segment.fwdCode A (addA A (ofNatA A 1) (mulA A (ofNatA A 4) file)) =
      fileCodeA A (pre ++ succA A value :: post) (zeroA A) := by
    simp only [segment, SafeSegA.fwdCode, fileCodeA_append, fileCodeA]
    rw [← pa_two_mul_two hPA file, ← onesCodeA_succ_right hPA]
  rw [fileEq] at copy
  simpa only [selectedCode, successCode, segment, SafeSegA.revCode, before, file] using
    arithReach_trans hPA scan
      (arithReach_trans hPA (arithReach_single hPA extra)
        (arithReach_trans hPA (arithReach_single hPA written) copy))

end OpenTuring.RegisterMachine.UnaryDecoder.LocalArithmetic
