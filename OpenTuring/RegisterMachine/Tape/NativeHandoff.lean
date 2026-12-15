module

public import OpenTuring.RegisterMachine.Tape.UnaryDecoderProtocol

/-! Native left-shifting unary arithmetic, stopping at the first return state.
Selector bounds are independent of the number or sizes of the later blocks.
Only the selector rows and arithmetic core are used; the return states may
hand off immediately. Register files have a blank exterior on the left;
the symbol and tape on the right of the two gate cells are arbitrary.
-/

@[expose] public section
namespace OpenTuring.RegisterMachine.UnaryDecoder.NativeHandoff

open OpenTuring.Machine.Binary.Terminal
open OpenTuring.RegisterMachine.UnaryFrame

variable {N R : Nat}

/-- The selector is on the marked cap; `padding` excludes that scanned cap. -/
def capFrame (q : Fin N) (head : Int) (padding : Nat)
    (registers : List Nat) (right : List Bool) : ZConfig N :=
  ⟨some q, head,
    ⟨List.replicate padding true ++ [false, false] ++ registerBits registers [],
      true, right⟩⟩

/-- The first unit of the selected block. The caller chooses the symbol
and all cells beyond the two zero gates. -/
def selectedFrame (q : Fin N) (head : Int) (pre : List Nat) (value : Nat)
    (post : List Nat) (cur : Bool) (right : List Bool) : ZConfig N :=
  ⟨some q, head,
    ⟨List.replicate value true ++ false :: registerBits post [], true,
      (registerBits pre []).reverse ++ false :: false :: cur :: right⟩⟩

/-- A success leaves one additional mark between the gate and the head. -/
def successFrame (q : Fin N) (head : Int) (registers : List Nat)
    (cur : Bool) (right : List Bool) : ZConfig N :=
  ⟨some q, head, ⟨true :: false :: false :: registerBits registers [], cur, right⟩⟩

/-- A zero return leaves the gate adjacent to the head. -/
def zeroFrame (q : Fin N) (head : Int) (registers : List Nat)
    (cur : Bool) (right : List Bool) : ZConfig N :=
  ⟨some q, head, ⟨false :: false :: registerBits registers [], cur, right⟩⟩

variable (M : TM N)

/-- Cross a prefix, independently of whether the following cell starts a
register or is the first exterior blank. -/
theorem select_prefix (chain : Nat → Fin N) (maxJ : Nat)
    (off : ∀ j, 1 ≤ j → j ≤ maxJ →
      M.trans (chain j) false = .go false .left (chain (j - 1)))
    (on : ∀ j, 1 ≤ j → j ≤ maxJ →
      M.trans (chain j) true = .go true .left (chain j))
    (pre : List Nat) (L : List Bool) (nextCur : Bool) (padding : Nat)
    (right : List Bool) (cap : Int) (index : pre.length + 2 ≤ maxJ) :
    ∃ k : Nat, 0 < k ∧
      M.zsteps k ⟨some (chain (pre.length + 2)), cap,
        ⟨List.replicate padding true ++ [false, false] ++ registerBits pre (nextCur :: L),
          true, right⟩⟩ =
      ⟨some (chain 0), cap - (padding + 1 : Nat) - 2 - (registerBits pre []).length,
        ⟨L, nextCur, (registerBits pre []).reverse ++ false :: false ::
          (List.replicate (padding + 1) true ++ right)⟩⟩ := by
  have first := TM.zsteps_scanLeft_replicate M (chain (pre.length + 2))
    true true (padding + 1) right
    (false :: registerBits pre (nextCur :: L)) false cap
    (on _ (by omega) index)
  have first' : M.zsteps (padding + 1)
      ⟨some (chain (pre.length + 2)), cap,
        ⟨List.replicate padding true ++ [false, false] ++ registerBits pre (nextCur :: L),
          true, right⟩⟩ =
      ⟨some (chain (pre.length + 2)), cap - (padding + 1 : Nat),
        ⟨false :: registerBits pre (nextCur :: L), false,
          List.replicate (padding + 1) true ++ right⟩⟩ := by
    simpa [List.replicate_succ, Zipper.withLeftPrefix_cons, List.append_assoc]
      using first
  have second : M.zstep
      ⟨some (chain (pre.length + 2)), cap - (padding + 1 : Nat),
        ⟨false :: registerBits pre (nextCur :: L), false,
          List.replicate (padding + 1) true ++ right⟩⟩ =
      ⟨some (chain (pre.length + 1)), cap - (padding + 1 : Nat) - 1,
        ⟨registerBits pre (nextCur :: L),
          false, false :: (List.replicate (padding + 1) true ++ right)⟩⟩ := by
    simp only [TM.zstep, off _ (by omega) index, Zipper.step, Zipper.write,
      Zipper.move, Zipper.moveLeft, List.headD_cons, List.tail_cons, displacement]
    exact ZConfig.ext (by simp) (by dsimp; omega) rfl
  obtain ⟨rest, _, finish⟩ := zsteps_chainScan M chain maxJ off on pre
    (by omega) L
    (false :: (List.replicate (padding + 1) true ++ right)) nextCur
    (cap - (padding + 1 : Nat) - 1)
  refine ⟨(padding + 1) + (1 + rest), by omega, ?_⟩
  rw [TM.zsteps_add, first', TM.zsteps_add, TM.zsteps_one, second, finish]
  exact ZConfig.ext rfl (by dsimp; omega) rfl

/-- Cross the cap, padding, gate and preceding blocks in a positive number of steps. -/
theorem select (chain : Nat → Fin N) (maxJ : Nat)
    (off : ∀ j, 1 ≤ j → j ≤ maxJ →
      M.trans (chain j) false = .go false .left (chain (j - 1)))
    (on : ∀ j, 1 ≤ j → j ≤ maxJ →
      M.trans (chain j) true = .go true .left (chain j))
    (pre post : List Nat) (value padding : Nat) (right : List Bool) (cap : Int)
    (index : pre.length + 2 ≤ maxJ) :
    ∃ k : Nat, 0 < k ∧
      M.zsteps k (capFrame (chain (pre.length + 2)) cap padding
        (pre ++ value :: post) right) =
      selectedFrame (chain 0) (cap - (padding + 1 : Nat) - 2 - (registerBits pre []).length)
        pre value post true (List.replicate padding true ++ right) := by
  have file : registerBits (pre ++ value :: post) [] =
      registerBits pre (true :: (List.replicate value true ++ false :: registerBits post [])) := by
    rw [registerBits_append, registerBits_cons, List.replicate_succ, List.cons_append]
  simpa only [capFrame, selectedFrame, file, List.replicate_succ (n := padding),
    List.cons_append] using select_prefix M chain maxJ off on pre
      (List.replicate value true ++ false :: registerBits post []) true padding right cap index

variable (hw : LeftShiftArithHW N R) (core : hw.CoreChecked M.trans Transition.go)
include core

/-- Copy the unbounded suffix and increment the selected block. Equality on full
tapes ignores redundant exterior blank cells introduced by the copy. -/
theorem increment (pre post : List Nat) (value : Nat) (cur : Bool)
    (right : List Bool) (head : Int) :
    M.Reaches (selectedFrame hw.copy0 head pre value post cur right).toConfig
      (successFrame hw.readSuccess (head + (registerBits pre []).length + 3)
        (pre ++ (value + 1) :: post) cur right).toConfig := by
  let xs := List.replicate (value + 1) true ++ (registerBits pre []).reverse
  let start := selectedFrame hw.copy0 head pre value post cur right
  let middle : ZConfig N :=
    ⟨some hw.copy0, head - (value + 1 : Nat),
      ⟨registerBits post [], false,
        List.replicate (value + 1) true ++ (registerBits pre []).reverse ++
          false :: false :: cur :: right⟩⟩
  let copied : ZConfig N :=
    ⟨some hw.copy1, head - (value + 1 : Nat) - 1,
      ⟨(registerBits post []).tail, (registerBits post []).headD false,
        true :: (xs ++ false :: false :: cur :: right)⟩⟩
  have scan : M.zsteps (value + 1) start = middle := by
    have law := TM.zsteps_scanLeft_replicate M hw.copy0 true true (value + 1)
      ((registerBits pre []).reverse ++ false :: false ::
        cur :: right)
      (registerBits post []) false head core.copy0On
    simpa [start, middle, selectedFrame, List.replicate_succ,
      Zipper.withLeftPrefix_cons, List.append_assoc] using law
  have written : M.zstep middle = copied := by
    simp only [middle, copied, TM.zstep, core.copy0Off, Zipper.step, Zipper.write, Zipper.move,
      Zipper.moveLeft, displacement]
    exact ZConfig.ext rfl (by dsimp; omega) (by
      simp [xs, List.replicate_succ, List.append_assoc])
  have safe : SafeRight xs :=
    .prepend_replicate_true (value + 1) (.registerBits_reverse pre)
  obtain ⟨steps, _, copying⟩ := zsteps_copyShiftAndReturn M
    hw.copy0 hw.copy1 hw.delTest hw.retS hw.gateArith hw.readSuccess
    core.copy0Off core.copy0On core.copy1Off core.copy1On core.delTestOn
    core.returnSuccessOff core.returnSuccessOn core.gateOff core.gateOn
    post safe right cur (head - (value + 1 : Nat) - 1)
  have file : xs.reverse ++ [true, false] ++ registerBits post [] =
      registerBits (pre ++ (value + 1) :: post) [] := by
    simp only [xs, List.reverse_append, List.reverse_replicate, List.reverse_reverse]
    rw [registerBits_append, registerBits_cons,
      registerBits_eq_append pre (List.replicate (value + 1 + 1) true ++
        false :: registerBits post []), List.replicate_succ' (n := value + 1)]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have finish :
      (M.zsteps steps copied).toConfig =
        (successFrame hw.readSuccess (head + (registerBits pre []).length + 3)
          (pre ++ (value + 1) :: post) cur right).toConfig := by
    change (M.zsteps steps copied).toConfig = _ at copying
    rw [copying]
    apply congrArg ZConfig.toConfig
    refine ZConfig.ext rfl ?_ ?_
    · dsimp [xs, successFrame]
      simp only [List.length_append, List.length_replicate, List.length_reverse]
      omega
    · apply Zipper.ext
      · exact congrArg (fun ys => true :: false :: false :: ys) file
      · rfl
      · rfl
  exact (TM.reaches_of_zsteps scan).trans
    ((TM.reaches_of_zsteps (k := 1) (by simpa only [TM.zsteps_one] using written)).trans
      ⟨steps, by rw [← TM.zsteps_toConfig]; exact finish⟩)

/-- Remove one mark and return across the preceding blocks. -/
theorem decrement_positive (pre post : List Nat) (value : Nat) (cur : Bool)
    (right : List Bool) (head : Int) :
    M.Reaches (selectedFrame hw.delBegin head pre (value + 1) post cur right).toConfig
      (successFrame hw.readSuccess (head + (registerBits pre []).length + 3)
        (pre ++ value :: post) cur right).toConfig := by
  let xs := true :: (registerBits pre []).reverse
  let returned : ZConfig N :=
    ⟨some hw.retS, head,
      Zipper.withRightPrefix
        (false :: (List.replicate value true ++ false :: registerBits post []))
        xs false (false :: cur :: right)⟩
  have erase : M.zsteps 2
      (selectedFrame hw.delBegin head pre (value + 1) post cur right) = returned := by
    simp only [selectedFrame, returned, xs, List.replicate_succ, List.cons_append,
      TM.zsteps_succ, TM.zsteps_zero, TM.zstep, core.delBeginOn, core.delTestOn, Zipper.step,
      Zipper.write, Zipper.move, Zipper.moveLeft, Zipper.moveRight,
      List.headD_cons, List.tail_cons, displacement, Zipper.withRightPrefix_cons]
    exact ZConfig.ext rfl (by dsimp; omega) rfl
  have safe : SafeRight xs := .cons_true (.registerBits_reverse pre)
  obtain ⟨steps, _, returning⟩ := zsteps_bubbleZeroRight M
    hw.retS hw.gateArith hw.copy1 hw.delTest hw.readSuccess
    core.returnSuccessOff core.returnSuccessOn core.gateOff core.gateOn
    core.copy1Off core.delTestOn safe
    (List.replicate value true ++ false :: registerBits post [])
    right cur head
  have file : xs.reverse ++ (List.replicate value true ++ false :: registerBits post []) =
      registerBits (pre ++ value :: post) [] := by
    simp only [xs, List.reverse_cons, List.reverse_reverse]
    rw [registerBits_append, registerBits_cons,
      registerBits_eq_append pre (List.replicate (value + 1) true ++
        false :: registerBits post []), List.replicate_succ]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have finish : M.zsteps steps returned =
      successFrame hw.readSuccess (head + (registerBits pre []).length + 3)
        (pre ++ value :: post) cur right := by
    change M.zsteps steps returned = _ at returning
    rw [returning]
    refine ZConfig.ext rfl ?_ ?_
    · dsimp [xs, successFrame]
      simp only [List.length_reverse]
      omega
    · apply Zipper.ext
      · exact congrArg (fun ys => true :: false :: false :: ys) file
      · rfl
      · rfl
  exact (TM.reaches_of_zsteps erase).trans (TM.reaches_of_zsteps finish)

/-- Test a zero block without changing the file. -/
theorem decrement_zero (pre post : List Nat) (cur : Bool)
    (right : List Bool) (head : Int) :
    M.Reaches (selectedFrame hw.delBegin head pre 0 post cur right).toConfig
      (zeroFrame hw.readZero (head + (registerBits pre []).length + 3)
        (pre ++ 0 :: post) cur right).toConfig := by
  let xs := true :: (registerBits pre []).reverse
  let returned : ZConfig N :=
    ⟨some hw.retZ, head,
      Zipper.withRightPrefix (false :: registerBits post [])
        xs false (false :: cur :: right)⟩
  have check : M.zsteps 2
      (selectedFrame hw.delBegin head pre 0 post cur right) = returned := by
    simp only [selectedFrame, returned, xs, List.replicate_zero, List.nil_append,
      TM.zsteps_succ, TM.zsteps_zero,
      TM.zstep, core.delBeginOn, core.delTestOff, Zipper.step, Zipper.write, Zipper.move,
      Zipper.moveLeft, Zipper.moveRight, List.headD_cons, List.tail_cons,
      displacement, Zipper.withRightPrefix_cons]
    exact ZConfig.ext rfl (by dsimp; omega) rfl
  have safe : SafeRight xs := .cons_true (.registerBits_reverse pre)
  obtain ⟨steps, _, returning⟩ := zsteps_decZeroReturn M
    hw.retZ hw.delBegin hw.delTest hw.readZero core.returnZeroOff core.returnZeroOn
    core.delBeginOff core.delBeginOn core.delTestOff safe (false :: registerBits post [])
    right cur head
  have file : xs.reverse ++ (false :: registerBits post []) =
      registerBits (pre ++ 0 :: post) [] := by
    simp only [xs, List.reverse_cons, List.reverse_reverse]
    rw [registerBits_append, registerBits_cons,
      registerBits_eq_append pre (List.replicate (0 + 1) true ++
        false :: registerBits post [])]
    simp only [List.replicate_succ, List.replicate_zero, List.nil_append,
      List.append_assoc, List.cons_append]
  have finish : M.zsteps steps returned =
      zeroFrame hw.readZero (head + (registerBits pre []).length + 3)
        (pre ++ 0 :: post) cur right := by
    change M.zsteps steps returned = _ at returning
    rw [returning]
    refine ZConfig.ext rfl ?_ ?_
    · dsimp [xs, zeroFrame]
      simp only [List.length_reverse]
      omega
    · apply Zipper.ext
      · exact congrArg (fun ys => false :: false :: ys) file
      · rfl
      · rfl
  exact (TM.reaches_of_zsteps check).trans (TM.reaches_of_zsteps finish)

end OpenTuring.RegisterMachine.UnaryDecoder.NativeHandoff
