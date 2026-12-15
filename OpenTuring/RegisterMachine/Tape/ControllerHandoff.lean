module
public import OpenTuring.RegisterMachine.Tape.NativeHandoff
public import OpenTuring.RegisterMachine.RegisterList

/-! Lift the raw unary arithmetic protocol to a controller boundary.
The success port may first turn around without changing the adjacent marks;
it need not be the scanner itself. Selection is bounded by the hardware,
not by the length of the physical file. In particular, no uninstalled
register is assumed to be present with value zero. -/

@[expose] public section
namespace OpenTuring.RegisterMachine.UnaryDecoder
open OpenTuring.Machine.Binary.Terminal
open OpenTuring.RegisterMachine.UnaryFrame
open NativeHandoff

variable {N R : Nat}

/-- The two return paths need only tolerate marked padding. -/
structure ControllerHandoff (M : TM N) (hw : LeftShiftArithHW N R)
    (resume : Fin N) (delay : Nat) : Prop where
  chains : hw.ChainsChecked M.trans Transition.go
  core : hw.CoreChecked M.trans Transition.go
  turn : ∀ (L R : List Bool) (head : Int),
    M.zsteps delay ⟨some hw.readSuccess, head, ⟨true :: L, true, R⟩⟩ =
      ⟨some resume, head, ⟨true :: L, true, R⟩⟩
  scan : M.trans resume true = .go true .right resume
  scanZero : M.trans hw.readZero true = .go true .right hw.readZero

namespace ControllerHandoff
variable {M : TM N} {hw : LeftShiftArithHW N R} {resume : Fin N} {delay : Nat}

/-- The controller's cell zero has been reached; the left list includes the cap. -/
def controllerFrame (q : Fin N) (head : Int) (padding : Nat)
    (registers : List Nat) (cur : Bool) (right : List Bool) : ZConfig N :=
  ⟨some q, head,
    ⟨List.replicate (padding + 1) true ++ [false, false] ++ registerBits registers [],
      cur, right⟩⟩

/-- Two local transition rows suffice to restore the head at a different scanner. -/
theorem turn_left_right {start via : Fin N}
    (first : M.trans start true = .go true .left via)
    (second : M.trans via true = .go true .right resume)
    (L R : List Bool) (head : Int) :
    M.zsteps 2 ⟨some start, head, ⟨true :: L, true, R⟩⟩ =
      ⟨some resume, head, ⟨true :: L, true, R⟩⟩ := by
  simp only [TM.zsteps_succ, TM.zsteps_zero, TM.zstep, first, second,
    Transition.go, Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft,
    Zipper.moveRight, List.headD_cons, List.tail_cons, displacement]
  exact ZConfig.ext rfl (by dsimp; omega) rfl

variable (h : ControllerHandoff M hw resume delay)
include h

/-- Complete the success handoff and cross all remaining padding to cell zero. -/
theorem success_to_controller (padding : Nat) (registers : List Nat)
    (cur : Bool) (right : List Bool) (cap : Int) :
    M.zsteps (delay + (padding + 1))
      ⟨some hw.readSuccess, cap - padding,
        ⟨true :: false :: false :: registerBits registers [], true,
          List.replicate padding true ++ cur :: right⟩⟩ =
      controllerFrame resume (cap + 1) (padding + 1) registers cur right := by
  rw [TM.zsteps_add, h.turn]
  have scan := TM.zsteps_scanRight_replicate M resume true true (padding + 1)
    (true :: false :: false :: registerBits registers []) right cur (cap - padding) h.scan
  simp only [List.replicate_succ, Zipper.withRightPrefix_cons] at scan
  rw [scan]
  refine ZConfig.ext rfl ?_ ?_
  · dsimp [controllerFrame]; omega
  · apply Zipper.ext
    · simp only [controllerFrame, List.replicate_succ', List.append_assoc,
        List.cons_append, List.nil_append]
      clear scan
      induction padding <;> simp_all [List.replicate_succ]
    · rfl
    · rfl

/-- The zero return crosses padding without extending it. -/
theorem zero_to_controller (padding : Nat) (registers : List Nat)
    (cur : Bool) (right : List Bool) (cap : Int) :
    M.zsteps (padding + 1)
      ⟨some hw.readZero, cap - padding,
        ⟨false :: false :: registerBits registers [], true,
          List.replicate padding true ++ cur :: right⟩⟩ =
      controllerFrame hw.readZero (cap + 1) padding registers cur right := by
  have scan := TM.zsteps_scanRight_replicate M hw.readZero true true (padding + 1)
    (false :: false :: registerBits registers []) right cur (cap - padding) h.scanZero
  simp only [List.replicate_succ, Zipper.withRightPrefix_cons] at scan
  rw [scan]
  exact ZConfig.ext rfl (by dsimp [controllerFrame]; omega) (by
    simp [controllerFrame, List.replicate_succ, List.append_assoc])

omit h in
private theorem from_selector (chain : Nat → Fin N) (maxJ : Nat)
    (off : ∀ j, 1 ≤ j → j ≤ maxJ →
      M.trans (chain j) false = .go false .left (chain (j - 1)))
    (on : ∀ j, 1 ≤ j → j ≤ maxJ →
      M.trans (chain j) true = .go true .left (chain j))
    (pre post : List Nat) (value padding : Nat) (right : List Bool) (cap : Int)
    (index : pre.length + 2 ≤ maxJ) {finish : Config N}
    (rest : M.Reaches (selectedFrame (chain 0)
      (cap - (padding + 1 : Nat) - 2 - (registerBits pre []).length)
      pre value post true (List.replicate padding true ++ right)).toConfig finish) :
    ∃ k, 0 < k ∧ M.steps k (capFrame (chain (pre.length + 2)) cap padding
      (pre ++ value :: post) right).toConfig = finish := by
  obtain ⟨selection, positive, selected⟩ := select M chain maxJ off on
    pre post value padding right cap index
  obtain ⟨steps, done⟩ := rest
  refine ⟨selection + steps, by omega, ?_⟩
  rw [TM.steps_add, ← TM.zsteps_toConfig, selected, done]

/-- Increment any of the installed registers, preserving every other register and
all controller cells. The success return extends the unary padding by one. -/
theorem increment (pre post : List Nat) (value padding : Nat)
    (cur : Bool) (right : List Bool) (cap : Int) (index : pre.length + 2 ≤ R + 1) :
    ∃ k : Nat, 0 < k ∧
      M.steps k
        (capFrame (hw.chainI (pre.length + 2)) cap padding
          (pre ++ value :: post) (cur :: right)).toConfig =
        (controllerFrame resume (cap + 1) (padding + 1)
          (pre ++ (value + 1) :: post) cur right).toConfig := by
  refine from_selector (M := M) hw.chainI (R + 1)
    (fun j lower upper => (h.chains.chainRows j lower upper).1)
    (fun j lower upper => (h.chains.chainRows j lower upper).2.1)
    pre post value padding (cur :: right) cap index ?_
  rw [h.chains.chainIBase]
  have changed := NativeHandoff.increment M hw h.core
    pre post value true (List.replicate padding true ++ cur :: right)
    (cap - (padding + 1 : Nat) - 2 - (registerBits pre []).length)
  have position : cap - (padding + 1 : Nat) - 2 - (registerBits pre []).length +
      (registerBits pre []).length + 3 = cap - padding := by omega
  rw [position] at changed
  exact changed.trans (TM.reaches_of_zsteps (h.success_to_controller padding _ cur right cap))

/-- Decrement a positive register, preserving every other register and all
controller cells. The success return extends the unary padding by one. -/
theorem decrement_positive (pre post : List Nat) (value padding : Nat)
    (cur : Bool) (right : List Bool) (cap : Int) (index : pre.length + 2 ≤ R + 1) :
    ∃ k : Nat, 0 < k ∧
      M.steps k
        (capFrame (hw.chainD (pre.length + 2)) cap padding
          (pre ++ (value + 1) :: post) (cur :: right)).toConfig =
        (controllerFrame resume (cap + 1) (padding + 1)
          (pre ++ value :: post) cur right).toConfig := by
  refine from_selector (M := M) hw.chainD (R + 1)
    (fun j lower upper => (h.chains.chainRows j lower upper).2.2.1)
    (fun j lower upper => (h.chains.chainRows j lower upper).2.2.2)
    pre post (value + 1) padding (cur :: right) cap index ?_
  rw [h.chains.chainDBase]
  have changed := NativeHandoff.decrement_positive M hw h.core
    pre post value true (List.replicate padding true ++ cur :: right)
    (cap - (padding + 1 : Nat) - 2 - (registerBits pre []).length)
  have position : cap - (padding + 1 : Nat) - 2 - (registerBits pre []).length +
      (registerBits pre []).length + 3 = cap - padding := by omega
  rw [position] at changed
  exact changed.trans (TM.reaches_of_zsteps (h.success_to_controller padding _ cur right cap))

/-- A zero test preserves the complete register file, padding and controller
cells and reaches the zero return state. -/
theorem decrement_zero (pre post : List Nat) (padding : Nat)
    (cur : Bool) (right : List Bool) (cap : Int) (index : pre.length + 2 ≤ R + 1) :
    ∃ k : Nat, 0 < k ∧
      M.steps k
        (capFrame (hw.chainD (pre.length + 2)) cap padding
          (pre ++ 0 :: post) (cur :: right)).toConfig =
        (controllerFrame hw.readZero (cap + 1) padding
          (pre ++ 0 :: post) cur right).toConfig := by
  refine from_selector (M := M) hw.chainD (R + 1)
    (fun j lower upper => (h.chains.chainRows j lower upper).2.2.1)
    (fun j lower upper => (h.chains.chainRows j lower upper).2.2.2)
    pre post 0 padding (cur :: right) cap index ?_
  rw [h.chains.chainDBase]
  have unchanged := NativeHandoff.decrement_zero M hw h.core
    pre post true (List.replicate padding true ++ cur :: right)
    (cap - (padding + 1 : Nat) - 2 - (registerBits pre []).length)
  have position : cap - (padding + 1 : Nat) - 2 - (registerBits pre []).length +
      (registerBits pre []).length + 3 = cap - padding := by omega
  rw [position] at unchanged
  exact unchanged.trans (TM.reaches_of_zsteps (h.zero_to_controller padding _ cur right cap))

/-- Store-level increment, in physical register order, with no bounds on values. -/
theorem increment_store (registers : Fin R → Nat) (register : Fin R)
    (padding : Nat) (cur : Bool) (right : List Bool) (cap : Int) :
    ∃ k : Nat, 0 < k ∧
      M.steps k
        (capFrame (hw.chainI (register.val + 2)) cap padding
          (List.ofFn registers) (cur :: right)).toConfig =
        (controllerFrame resume (cap + 1) (padding + 1)
          (List.ofFn (OpenTuring.Store.set registers register (registers register + 1)))
          cur right).toConfig := by
  have run := h.increment (regPrefix registers register) (regSuffix registers register)
    (registers register) padding cur right cap (by rw [regPrefix_length]; omega)
  simpa only [regPrefix_length, ← ofFn_split, ← ofFn_updateReg] using run

/-- Store-level positive decrement in physical register order. -/
theorem decrement_positive_store (registers : Fin R → Nat) (register : Fin R)
    (value padding : Nat) (positive : registers register = value + 1)
    (cur : Bool) (right : List Bool) (cap : Int) :
    ∃ k : Nat, 0 < k ∧
      M.steps k
        (capFrame (hw.chainD (register.val + 2)) cap padding
          (List.ofFn registers) (cur :: right)).toConfig =
        (controllerFrame resume (cap + 1) (padding + 1)
          (List.ofFn (OpenTuring.Store.set registers register value)) cur right).toConfig := by
  have run := h.decrement_positive (regPrefix registers register) (regSuffix registers register)
    value padding cur right cap (by rw [regPrefix_length]; omega)
  rw [← positive] at run
  simpa only [regPrefix_length, ← ofFn_split, ← ofFn_updateReg] using run

/-- Store-level zero test in physical register order. -/
theorem decrement_zero_store (registers : Fin R → Nat) (register : Fin R)
    (padding : Nat) (zero : registers register = 0)
    (cur : Bool) (right : List Bool) (cap : Int) :
    ∃ k : Nat, 0 < k ∧
      M.steps k
        (capFrame (hw.chainD (register.val + 2)) cap padding
          (List.ofFn registers) (cur :: right)).toConfig =
        (controllerFrame hw.readZero (cap + 1) padding (List.ofFn registers) cur right).toConfig := by
  have run := h.decrement_zero (regPrefix registers register) (regSuffix registers register)
    padding cur right cap (by rw [regPrefix_length]; omega)
  have file : regPrefix registers register ++ 0 :: regSuffix registers register =
      List.ofFn registers := by rw [← zero, ← ofFn_split]
  simpa only [regPrefix_length, file] using run

end ControllerHandoff
end OpenTuring.RegisterMachine.UnaryDecoder
