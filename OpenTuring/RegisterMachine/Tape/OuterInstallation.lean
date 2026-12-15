module
public import OpenTuring.RegisterMachine.Tape.ControllerHandoff

/-! Installation by an outer decrement. The certified file need not contain
all the registers of the target layout. The first decrement beyond the file
borrows a mark from its last positive entry and installs a new zero block.
The caller proves two short local runs and the scanner rows. -/

@[expose] public section
namespace OpenTuring.RegisterMachine.UnaryDecoder
open OpenTuring.Machine.Binary.Terminal
open OpenTuring.RegisterMachine.UnaryFrame
open NativeHandoff ControllerHandoff

variable {N R : Nat}

/-- The local interfaces only constrain the specified cells. The step
counts in the two short runs may depend on the actual controller. -/
structure OuterInstallation (M : TM N) (hw : LeftShiftArithHW N R)
    (resume via : Fin N) : Prop where
  chains : hw.ChainsChecked M.trans Transition.go
  on : M.trans resume true = .go true .right resume
  off : M.trans resume false = .go false .right via
  afterOff : M.trans via true = .go true .right resume
  borrow : ∀ (L R : List Bool) (head : Int), ∃ k,
    M.zsteps k ⟨some hw.delBegin, head, ⟨L, false, false :: true :: R⟩⟩ =
      ⟨some resume, head + 2, ⟨true :: false :: L, false, R⟩⟩
  gate : ∀ (L R : List Bool) (head : Int), ∃ k,
    M.zsteps k ⟨some resume, head, ⟨L, false, false :: true :: true :: R⟩⟩ =
      ⟨some resume, head + 3, ⟨true :: false :: false :: L, true, R⟩⟩

namespace OuterInstallation
variable {M : TM N} {hw : LeftShiftArithHW N R} {resume via : Fin N}
  (h : OuterInstallation M hw resume via)
include h

private theorem select_outer (registers : List Nat) (padding : Nat)
    (right : List Bool) (cap : Int) (index : registers.length + 2 ≤ R + 1) :
    ∃ k, 0 < k ∧ M.steps k
      (capFrame (hw.chainD (registers.length + 2)) cap padding registers right).toConfig =
      (⟨some hw.delBegin, cap - (padding + 1 : Nat) - 2 - (registerBits registers []).length,
        ⟨[], false, (registerBits registers []).reverse ++ false :: false ::
          (List.replicate (padding + 1) true ++ right)⟩⟩ : ZConfig N).toConfig := by
  let extended : ZConfig N :=
    ⟨some (hw.chainD (registers.length + 2)), cap,
      ⟨List.replicate padding true ++ [false, false] ++ registerBits registers [false], true, right⟩⟩
  have same : extended.toConfig =
      (capFrame (hw.chainD (registers.length + 2)) cap padding registers right).toConfig := by
    refine Config.ext rfl rfl ?_
    dsimp [extended, capFrame, ZConfig.toConfig]
    rw [registerBits_eq_append registers [false]]
    simpa only [List.replicate_succ, List.replicate_zero, List.nil_append,
      List.append_nil, List.append_assoc] using
      (Zipper.toTape_append_replicate_false
        (List.replicate padding true ++ [false, false] ++ registerBits registers []) right true 1 0 cap)
  obtain ⟨k, pos, run⟩ := select_prefix M hw.chainD (R + 1)
    (fun j lower upper => (h.chains.chainRows j lower upper).2.2.1)
    (fun j lower upper => (h.chains.chainRows j lower upper).2.2.2)
    registers [] false padding right cap index
  rw [h.chains.chainDBase] at run
  refine ⟨k, pos, ?_⟩
  rw [← same, ← TM.zsteps_toConfig]
  exact congrArg ZConfig.toConfig run

/-- The scanner crosses a safe rightward register string without changing it. -/
theorem scan_safe {xs : List Bool} (safe : SafeRight xs)
    (L R : List Bool) (nextCur : Bool) (head : Int) :
    M.zsteps xs.length ⟨some resume, head, Zipper.withRightPrefix L xs nextCur R⟩ =
      ⟨some resume, head + xs.length, ⟨xs.reverse ++ L, nextCur, R⟩⟩ := by
  induction safe generalizing L head with
  | nil => simp [Zipper.withRightPrefix]
  | @cons_true xs safe ih =>
      simp only [List.length_cons, TM.zsteps_succ, Zipper.withRightPrefix_cons,
        TM.zstep, h.on, Zipper.step, Zipper.write, Zipper.move, Zipper.moveRight,
        displacement]
      have next : (⟨true :: L, (xs ++ nextCur :: R).headD false,
          (xs ++ nextCur :: R).tail⟩ : Zipper) =
          Zipper.withRightPrefix (true :: L) xs nextCur R := by cases xs <;> rfl
      rw [next, ih]
      exact ZConfig.ext rfl (by dsimp; omega) (by simp [List.reverse_cons, List.append_assoc])
  | @cons_false_true xs safe ih =>
      simp only [List.length_cons, TM.zsteps_succ, Zipper.withRightPrefix_cons,
        List.cons_append, TM.zstep, h.off, h.afterOff, Zipper.step, Zipper.write,
        Zipper.move, Zipper.moveRight, List.headD_cons, List.tail_cons, displacement]
      have next : (⟨true :: false :: L, (xs ++ nextCur :: R).headD false,
          (xs ++ nextCur :: R).tail⟩ : Zipper) =
          Zipper.withRightPrefix (true :: false :: L) xs nextCur R := by cases xs <;> rfl
      rw [next, ih]
      exact ZConfig.ext rfl (by dsimp; omega) (by simp [List.reverse_cons, List.append_assoc])

/-- The absent outer register is installed as zero by borrowing one from the
positive last existing value. The controller contents and padding are unchanged.
The padding parameter is written as a successor because the gate crossing uses
the first two cap/padding cells. -/
theorem install_outer (pre : List Nat) (value padding : Nat)
    (cur : Bool) (right : List Bool) (cap : Int) (index : pre.length + 3 ≤ R + 1) :
    ∃ k, 0 < k ∧ M.steps k
      (capFrame (hw.chainD (pre.length + 3)) cap (padding + 1)
        (pre ++ [value + 1]) (cur :: right)).toConfig =
      (controllerFrame resume (cap + 1) (padding + 1)
        (pre ++ [value, 0]) cur right).toConfig := by
  let height := cap - (padding + 1 + 1 : Nat) - 2 - (registerBits (pre ++ [value + 1]) []).length
  let xs := false :: (List.replicate (value + 1) true ++ (registerBits pre []).reverse)
  let boundary : ZConfig N :=
    ⟨some hw.delBegin, height, ⟨[], false, (registerBits (pre ++ [value + 1]) []).reverse ++
      false :: false :: (List.replicate (padding + 1 + 1) true ++ cur :: right)⟩⟩
  let borrowed : ZConfig N :=
    ⟨some resume, height + 2,
      ⟨[true, false], false, List.replicate (value + 1) true ++ (registerBits pre []).reverse ++
        false :: false :: (List.replicate (padding + 1 + 1) true ++ cur :: right)⟩⟩
  let gated : ZConfig N :=
    ⟨some resume, height + 2 + xs.length,
      ⟨xs.reverse ++ [true, false], false,
        false :: true :: true :: (List.replicate padding true ++ cur :: right)⟩⟩
  let crossed : ZConfig N :=
    ⟨some resume, height + 2 + xs.length + 3,
      ⟨true :: false :: false :: (xs.reverse ++ [true, false]), true,
        List.replicate padding true ++ cur :: right⟩⟩
  obtain ⟨selection, positive, selected⟩ := h.select_outer (pre ++ [value + 1]) (padding + 1)
    (cur :: right) cap (by simpa only [List.length_append, List.length_cons, List.length_nil,
      Nat.add_assoc] using index)
  have reversed : (registerBits (pre ++ [value + 1]) []).reverse =
      false :: true :: (List.replicate (value + 1) true ++ (registerBits pre []).reverse) := by
    rw [registerBits_append, registerBits_eq_append pre (registerBits [value + 1] [])]
    simp only [registerBits, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.reverse_replicate, List.nil_append, List.singleton_append]
    rw [List.replicate_succ (n := value + 1)]
    rfl
  obtain ⟨borrowSteps, borrow⟩ := h.borrow [] (List.replicate (value + 1) true ++
    (registerBits pre []).reverse ++ false :: false ::
    (List.replicate (padding + 1 + 1) true ++ cur :: right)) height
  have borrowRun : M.zsteps borrowSteps boundary = borrowed := by
    simpa only [boundary, borrowed, reversed, List.cons_append, List.append_assoc] using borrow
  have safe : SafeRight xs := by
    dsimp [xs]
    rw [List.replicate_succ, List.cons_append]
    exact .cons_false_true (.prepend_replicate_true value (.registerBits_reverse pre))
  have scanRun : M.zsteps xs.length borrowed = gated := by
    simpa [borrowed, gated, xs, List.replicate_succ, List.append_assoc,
      Zipper.withRightPrefix] using
      (h.scan_safe safe [true, false]
        (false :: true :: true :: (List.replicate padding true ++ cur :: right)) false (height + 2))
  obtain ⟨gateSteps, gate⟩ := h.gate (xs.reverse ++ [true, false]) (List.replicate padding true ++ cur :: right)
      (height + 2 + xs.length)
  have gateRun : M.zsteps gateSteps gated = crossed := gate
  have file : xs.reverse ++ [true, false] = registerBits (pre ++ [value, 0]) [] := by
    dsimp [xs]
    rw [List.reverse_cons, List.reverse_append, List.reverse_replicate, List.reverse_reverse,
      registerBits_append, registerBits_eq_append pre (registerBits [value, 0] [])]
    simp [registerBits, List.append_assoc]
  have length : (registerBits (pre ++ [value + 1]) []).length =
      (registerBits pre []).length + value + 3 := by
    rw [registerBits_append, registerBits_eq_append pre (registerBits [value + 1] [])]
    simp [registerBits]
    omega
  have finalScan : M.zsteps (padding + 1) crossed =
      controllerFrame resume (cap + 1) (padding + 1) (pre ++ [value, 0]) cur right := by
    have scan := TM.zsteps_scanRight_replicate M resume true true (padding + 1)
      (true :: false :: false :: (xs.reverse ++ [true, false])) right cur
      (height + 2 + xs.length + 3) h.on
    simp only [List.replicate_succ, Zipper.withRightPrefix_cons] at scan
    change M.zsteps (padding + 1) crossed = _ at scan
    rw [scan]
    refine ZConfig.ext rfl ?_ ?_
    · dsimp [controllerFrame, height, xs]
      simp only [length, List.length_append, List.length_replicate,
        List.length_reverse]
      omega
    · apply Zipper.ext
      · change List.replicate (padding + 1) true ++
          true :: false :: false :: (xs.reverse ++ [true, false]) =
          List.replicate (padding + 1 + 1) true ++ [false, false] ++
            registerBits (pre ++ [value, 0]) []
        rw [file, List.replicate_succ' (n := padding + 1)]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      · rfl
      · rfl
  have run : M.zsteps (borrowSteps + (xs.length + (gateSteps + (padding + 1)))) boundary =
      controllerFrame resume (cap + 1) (padding + 1) (pre ++ [value, 0]) cur right := by
    rw [TM.zsteps_add, borrowRun, TM.zsteps_add, scanRun, TM.zsteps_add, gateRun, finalScan]
  refine ⟨selection + (borrowSteps + (xs.length + (gateSteps + (padding + 1)))), by omega, ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc] at selected
  rw [TM.steps_add, selected, ← TM.zsteps_toConfig, run]

end OuterInstallation
end OpenTuring.RegisterMachine.UnaryDecoder
