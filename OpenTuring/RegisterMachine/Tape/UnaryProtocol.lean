/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT

-/
module

public import OpenTuring.Machine.Binary.Zipper
public import OpenTuring.RegisterMachine.Tape.UnaryFrame

/-! A left-shifting unary register protocol with caller-supplied transition rows. -/

@[expose] public section

namespace OpenTuring.RegisterMachine.UnaryProtocol

open OpenTuring.Machine.Binary
open OpenTuring.RegisterMachine.UnaryFrame

variable {Q : Type}

/-- A transition can move into an explicit terminal state. Replay then stutters
at that terminal configuration. -/
abbrev Rows (Q : Type) := Q → Bool → Action (Option Q)

def replayStep (rows : Rows Q) (z : Zipper (Option Q)) : Zipper (Option Q) :=
  match z.state with
  | none => z
  | some q => z.applyAction (rows q z.head)

def replay (rows : Rows Q) : Nat → Zipper (Option Q) → Zipper (Option Q)
  | 0, z => z
  | n + 1, z => replay rows n (replayStep rows z)

theorem replay_zero (rows : Rows Q) (z : Zipper (Option Q)) : replay rows 0 z = z := rfl

theorem replay_one (rows : Rows Q) (z : Zipper (Option Q)) :
    replay rows 1 z = replayStep rows z := rfl

theorem replay_succ (rows : Rows Q) (n : Nat) (z : Zipper (Option Q)) :
    replay rows (n + 1) z = replay rows n (replayStep rows z) := rfl

theorem replay_add (rows : Rows Q) (n m : Nat) (z : Zipper (Option Q)) :
    replay rows (n + m) z = replay rows m (replay rows n z) := by
  induction n generalizing z with
  | zero => simp only [Nat.zero_add, replay_zero]
  | succ n ih => rw [Nat.succ_add, replay_succ, ih, replay_succ]

/-- Construct a live zipper from a tape window and an absolute head coordinate. -/
def frame (q : Q) (position : Int) (tape : List Bool × Bool × List Bool) : Zipper (Option Q) :=
  ⟨some q, position, tape.1, tape.2.1, tape.2.2⟩

private theorem frame_congr {q : Q} {p p' : Int} {t t' : List Bool × Bool × List Bool}
    (hp : p = p') (ht : t = t') : frame q p t = frame q p' t' := by
  cases hp
  cases ht
  rfl

private theorem tape_congr {l l' r r' : List Bool} {c c' : Bool}
    (hl : l = l') (hc : c = c') (hr : r = r') :
    (l, c, r) = (l', c', r') := by
  cases hl
  cases hc
  cases hr
  rfl

/-- Put the head at the first rightward prefix cell, or at the supplied
boundary symbol if the prefix is empty. -/
def withRightPrefix (L : List Bool) : List Bool → Bool → List Bool → List Bool × Bool × List Bool
  | [], c, R => (L, c, R)
  | x :: xs, c, R => (L, x, xs ++ c :: R)

/-- Put the head at the first leftward prefix cell. -/
def withLeftPrefix (R : List Bool) : List Bool → Bool → List Bool → List Bool × Bool × List Bool
  | [], c, L => (L, c, R)
  | x :: xs, c, L => (xs ++ c :: L, x, R)

theorem scanLeft_replicate (rows : Rows Q) (q : Q) (b written : Bool)
    (n : Nat) (R L : List Bool) (nextCur : Bool) (head : Int)
    (scan : rows q b = ⟨written, .left, some q⟩) :
    replay rows n (frame q head (withLeftPrefix R (List.replicate n b) nextCur L)) =
      frame q (head - n) (L, nextCur, List.replicate n written ++ R) := by
  induction n generalizing R head with
  | zero => simp [replay_zero, withLeftPrefix]
  | succ n ih =>
    have first :
        replayStep rows (frame q head (withLeftPrefix R (List.replicate (n + 1) b) nextCur L)) =
        frame q (head - 1) (withLeftPrefix (written :: R) (List.replicate n b) nextCur L) := by
      rw [List.replicate_succ]
      cases n <;>
        simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
          withLeftPrefix, replayStep, frame, scan, Zipper.applyAction, List.tail_cons, List.headD_cons]
    rw [replay_succ, first, ih]
    exact frame_congr (by omega) (tape_congr rfl rfl (by
      simp [List.replicate_succ', List.append_assoc]))

variable (rows : Rows Q)

/-- Leftward register-selector chain scan (`chain (pre.length + 1) → chain 0`):
starting at `chain (pre.length + 1)` on the second gate `false` (with `registerBits pre []` followed by
`nextCur :: L` to its left), scans left across `0` and all `pre` registers to land in `chain 0`
on `nextCur`. -/
theorem chainScan (chain : ℕ → Q) (maxJ : ℕ)
    (h0 : ∀ j, 1 ≤ j → j ≤ maxJ → rows (chain j) false = ⟨false, .left, some (chain (j - 1))⟩)
    (h1 : ∀ j, 1 ≤ j → j ≤ maxJ → rows (chain j) true = ⟨true, .left, some (chain j)⟩)
    (pre : List ℕ) (hbound : pre.length + 1 ≤ maxJ)
    (L R : List Bool) (nextCur : Bool) (head : ℤ) :
    ∃ k : ℕ, 0 < k ∧
      replay rows k (frame (chain (pre.length + 1)) (head) (⟨registerBits pre (nextCur :: L), false, R⟩)) =
      (frame (chain 0) (head - 1 - (registerBits pre []).length) (⟨L, nextCur, (registerBits pre []).reverse ++ false :: R⟩)) := by
  induction pre generalizing L R nextCur head with
  | nil =>
    have htr := h0 1 (by omega) (by omega)
    refine ⟨1, by omega, ?_⟩
    simp only [List.length_nil, Nat.zero_add, registerBits, List.reverse_nil, List.nil_append,
      replay_one, replayStep, frame, htr, Zipper.applyAction, List.headD_cons, List.tail_cons]
    congr 1
    omega
  | cons v vs ih =>
    have hj_pos : 1 ≤ vs.length + 2 := by omega
    have hj_le : vs.length + 2 ≤ maxJ := by simpa using hbound
    have htr0 := h0 (vs.length + 2) hj_pos hj_le
    have htr1_prev := h1 (vs.length + 1) (by omega) (by omega)
    -- Step 1: cross the current `false` onto the first `true` of `v` in `chain (vs.length + 1)`
    have hstep1 :
        replayStep rows (frame (chain (vs.length + 2)) (head) (⟨List.replicate (v + 1) true ++ false :: registerBits vs (nextCur :: L), false, R⟩)) =
        (frame (chain (vs.length + 1)) (head - 1) (withLeftPrefix (false :: R) (List.replicate (v +
            1) true) false (registerBits vs (nextCur :: L)))) := by
      simp only [List.replicate_succ, List.cons_append, replayStep, frame, htr0,
        Zipper.applyAction, List.headD_cons, List.tail_cons, withLeftPrefix]
      have hsub : vs.length + 2 - 1 = vs.length + 1 := by omega
      rw [hsub]
    -- Step 2: scan left across `v + 1` `true`s in `chain (vs.length + 1)` onto the separator
    -- `false`
    have hscan := scanLeft_replicate rows (chain (vs.length + 1)) true true (v + 1)
      (false :: R) (registerBits vs (nextCur :: L)) false (head - 1) htr1_prev
    -- Step 3: apply IH on `vs`
    rcases ih (by simp only [List.length_cons] at hbound; omega) L
        (List.replicate (v + 1) true ++ false :: R) nextCur
        (head - 1 - ((v + 1 : ℕ) : ℤ)) with ⟨k', _, hk'⟩
    refine ⟨1 + (v + 1) + k', by omega, ?_⟩
    simp only [List.length_cons, registerBits_cons]
    have hlen : (List.replicate (v + 1) true ++ false :: registerBits vs []).length =
        (v + 1) + 1 + (registerBits vs []).length := by
      simp [List.length_replicate]; omega
    have hrev : (List.replicate (v + 1) true ++ false :: registerBits vs []).reverse ++ false :: R =
        (registerBits vs []).reverse ++ false :: (List.replicate (v + 1) true ++ false :: R) := by
      have hsplit : List.replicate (v + 1) true ++ false :: registerBits vs [] =
          (List.replicate (v + 1) true ++ [false]) ++ registerBits vs [] := by simp [List.append_assoc]
      rw [hsplit, List.reverse_append, List.reverse_append, List.reverse_replicate,
        List.reverse_singleton]
      simp [List.append_assoc]
    rw [replay_add, replay_add, replay_one, hstep1, hscan, hk']
    exact frame_congr (by rw [hlen]; omega) (tape_congr rfl rfl hrev.symm)

/-- Move a blank cell right across a safe segment to a two-blank gate.
The segment and gate shift left by one cell, and the head reaches `nextCur`. -/
theorem bubbleZeroRight (retS gateArith copy1 delTest readSuccess : Q)
    (hretS0 : rows retS false = ⟨false, .right, some gateArith⟩)
    (hretS1 : rows retS true = ⟨true, .left, some retS⟩)
    (hgate0 : rows gateArith false = ⟨true, .right, some readSuccess⟩)
    (hgate1 : rows gateArith true = ⟨true, .left, some copy1⟩)
    (hcopy1_0 : rows copy1 false = ⟨true, .right, some delTest⟩)
    (hdelT1 : rows delTest true = ⟨false, .right, some retS⟩)
    {xs : List Bool} (hsafe : SafeRight xs)
    (L R : List Bool) (nextCur : Bool) (head : ℤ) :
    ∃ k : ℕ, 0 < k ∧
      replay rows k (frame retS (head) (withRightPrefix (false :: L) xs false (false :: nextCur :: R))) =
      (frame readSuccess (head + xs.length + 2) (⟨true :: false :: false :: (xs.reverse ++ L), nextCur, R⟩)) := by
  induction hsafe generalizing L head with
  | nil =>
    refine ⟨2, by omega, ?_⟩
    simp only [withRightPrefix, List.length_nil, List.reverse_nil, List.nil_append,
      replay_succ, replay_zero, replayStep, frame, hretS0, hgate0,
      Zipper.applyAction, List.headD_cons, List.tail_cons]
    congr 1
    omega
  | @cons_true xs' h' ih =>
    -- 5-step cycle: `retS(1->L)` -> `retS(0->R,gateArith)` -> `gateArith(1->L,copy1)` ->
    -- `copy1(0->1,R,delTest)` -> `delTest(1->0,R,retS)`! Swaps `[0][1]` -> `[1][0]`!
    have h5 :
        replay rows 5 (frame retS (head) (withRightPrefix (false :: L) (true :: xs') false (false :: nextCur :: R))) =
        (frame retS (head + 1) (withRightPrefix (false :: true :: L) xs' false (false :: nextCur :: R))) := by
      cases xs' with
      | nil =>
        simp only [withRightPrefix,
          replay_succ, replay_zero, replayStep, frame, hretS1, hretS0, hgate1, hcopy1_0, hdelT1,
          Zipper.applyAction, List.headD_cons, List.tail_cons]
        congr 1
        omega
      | cons y ys =>
        simp only [withRightPrefix,
          replay_succ, replay_zero, replayStep, frame, hretS1, hretS0, hgate1, hcopy1_0, hdelT1,
          Zipper.applyAction, List.headD_cons, List.tail_cons]
        congr 1
        omega
    rcases ih (true :: L) (head + 1) with ⟨k', _, hk'⟩
    refine ⟨5 + k', by omega, ?_⟩
    rw [replay_add, h5, hk']
    exact frame_congr (by simp; omega)
      (tape_congr (by simp [List.reverse_cons, List.append_assoc]) rfl rfl)
  | @cons_false_true xs' h' ih =>
    -- 4-step cycle: `retS(0->R,gateArith)` -> `gateArith(1->L,copy1)` ->
    -- `copy1(0->1,R,delTest)` -> `delTest(1->0,R,retS)`! Moves `[0_hole][0][1]` ->
    -- `[0][1][0_hole]`!
    have h4 :
        replay rows 4 (frame retS (head) (withRightPrefix (false :: L) (false :: true :: xs') false
            (false :: nextCur :: R))) =
        (frame retS (head + 2) (withRightPrefix (false :: true :: false :: L) xs' false (false :: nextCur :: R))) :=
            by
      cases xs' with
      | nil =>
        simp only [withRightPrefix,
          List.cons_append, List.nil_append,
          replay_succ, replay_zero, replayStep, frame, hretS0, hgate1, hcopy1_0, hdelT1,
          Zipper.applyAction, List.headD_cons, List.tail_cons]
        congr 1
        omega
      | cons y ys =>
        simp only [withRightPrefix, List.cons_append,
          replay_succ, replay_zero, replayStep, frame, hretS0, hgate1, hcopy1_0, hdelT1,
          Zipper.applyAction, List.headD_cons, List.tail_cons]
        congr 1
        omega
    rcases ih (true :: false :: L) (head + 2) with ⟨k', _, hk'⟩
    refine ⟨4 + k', by omega, ?_⟩
    rw [replay_add, h4, hk']
    exact frame_congr (by simp; omega)
      (tape_congr (by simp [List.reverse_cons, List.append_assoc]) rfl rfl)

/-- Shift the register suffix left and return the head to the exit gate.
The returned left zipper omits the outermost blank cell. -/
theorem copyShiftAndReturn (copy0 copy1 delTest retS gateArith readSuccess : Q)
    (hcopy0_0 : rows copy0 false = ⟨true, .left, some copy1⟩)
    (hcopy0_1 : rows copy0 true = ⟨true, .left, some copy0⟩)
    (hcopy1_0 : rows copy1 false = ⟨true, .right, some delTest⟩)
    (hcopy1_1 : rows copy1 true = ⟨false, .left, some copy0⟩)
    (hdelT1 : rows delTest true = ⟨false, .right, some retS⟩)
    (hretS0 : rows retS false = ⟨false, .right, some gateArith⟩)
    (hretS1 : rows retS true = ⟨true, .left, some retS⟩)
    (hgate0 : rows gateArith false = ⟨true, .right, some readSuccess⟩)
    (hgate1 : rows gateArith true = ⟨true, .left, some copy1⟩)
    (post : List ℕ) {xs : List Bool} (hsafe : SafeRight xs)
    (R : List Bool) (nextCur : Bool) (head : ℤ) :
    ∃ k : ℕ, 0 < k ∧
      replay rows k (frame copy1 head
        ((registerBits post []).tail, (registerBits post []).headD false,
          true :: (xs ++ false :: false :: nextCur :: R))) =
      frame readSuccess (head + xs.length + 4)
        ((true :: false :: false :: (xs.reverse ++ [true, false] ++ registerBits post [])).dropLast,
          nextCur, R) := by
  induction post generalizing xs head with
  | nil =>
    -- 2 steps (`copy1(0->1,R,delTest)` -> `delTest(1->0,R,retS)`) + `bubbleZeroRight` + 1
    -- left blank!
    have h2 :
        replay rows 2 (frame copy1 (head) (⟨[], false, true :: (xs ++ false :: false :: nextCur :: R)⟩)) =
        (frame retS (head + 2) (withRightPrefix [false, true] xs false (false :: nextCur :: R))) := by
      cases xs with
      | nil =>
        simp only [withRightPrefix, List.nil_append,
          replay_succ, replay_zero, replayStep, frame, hcopy1_0, hdelT1,
          Zipper.applyAction, List.headD_cons, List.tail_cons]
        congr 1
        omega
      | cons y ys =>
        simp only [withRightPrefix, List.cons_append,
          replay_succ, replay_zero, replayStep, frame, hcopy1_0, hdelT1,
          Zipper.applyAction, List.headD_cons, List.tail_cons]
        congr 1
        omega
    rcases bubbleZeroRight rows retS gateArith copy1 delTest readSuccess
        hretS0 hretS1 hgate0 hgate1 hcopy1_0 hdelT1 hsafe [true] R nextCur (head + 2) with
      ⟨kB, _, hB⟩
    refine ⟨2 + kB, by omega, ?_⟩
    simp only [registerBits, List.tail_nil, List.headD_nil, List.append_nil]
    rw [replay_add, h2, hB]
    apply frame_congr (by omega)
    apply tape_congr _ rfl rfl
    have last : true :: false :: false :: (xs.reverse ++ [true, false]) =
        (true :: false :: false :: (xs.reverse ++ [true])) ++ [false] := by
      simp [List.append_assoc]
    rw [last, List.dropLast_concat]
  | cons p post' ih =>
    -- Step 1 (`copy1(1->0,L,copy0)`), Step 2 (`copy0` scans left `p` `true`s), Step 3
    -- (`copy0(0->1,L,copy1)`)
    have h1 :
        replayStep rows (frame copy1 (head) (⟨List.replicate p true ++ false :: registerBits post' [], true,
            true :: (xs ++ false :: false :: nextCur :: R)⟩)) =
        (frame copy0 (head - 1) (withLeftPrefix (false :: true :: (xs ++ false :: false :: nextCur :: R))
            (List.replicate p true) false (registerBits post' []))) := by
      cases hp : List.replicate p true with
      | nil =>
        simp only [List.nil_append, replayStep, frame, hcopy1_1, Zipper.applyAction, List.headD_cons, List.tail_cons, withLeftPrefix]
      | cons a as =>
        have ha : a = true := by
          have : a ∈ List.replicate p true := by rw [hp]; simp
          exact List.eq_of_mem_replicate this
        subst ha
        simp only [List.cons_append, replayStep, frame, hcopy1_1, Zipper.applyAction, List.headD_cons, List.tail_cons, withLeftPrefix]
    have hscan := scanLeft_replicate rows copy0 true true p
      (false :: true :: (xs ++ false :: false :: nextCur :: R)) (registerBits post' []) false (head -
        1) hcopy0_1
    have h3 :
        replayStep rows (frame copy0 (head - 1 - p) (⟨registerBits post' [], false,
            List.replicate p true ++ false :: true :: (xs ++ false :: false :: nextCur :: R)⟩)) =
        (frame copy1 (head - 1 - p - 1) (⟨(registerBits post' []).tail, (registerBits post' []).headD false,
            true :: ((List.replicate p true ++ false :: true :: xs) ++
              false :: false :: nextCur :: R)⟩)) := by
      simp only [replayStep, frame, hcopy0_0, Zipper.applyAction, List.append_assoc, List.cons_append]
    have hsafe' : SafeRight (List.replicate p true ++ false :: true :: xs) :=
      .prepend_replicate_true p (.cons_false_true hsafe)
    rcases ih hsafe' (head - 1 - p - 1) with ⟨k', _, hk'⟩
    refine ⟨1 + p + 1 + k', by omega, ?_⟩
    have hfile_cons : (registerBits (p :: post') []).tail = List.replicate p true ++
      false :: registerBits post' [] ∧
        (registerBits (p :: post') []).headD false = true := by
      simp [registerBits, List.replicate_succ]
    rw [hfile_cons.1, hfile_cons.2, replay_add, replay_add, replay_add,
      replay_one, replay_one, h1, hscan, h3, hk']
    have hhd : head - 1 - (p : ℤ) - 1 + ((List.replicate p true ++
      false :: true :: xs).length : ℤ) + 4 =
        head + (xs.length : ℤ) + 4 := by
      simp [List.length_replicate]; omega
    have hL :
        (List.replicate p true ++ false :: true :: xs).reverse ++ [true, false] ++ registerBits post' [] =
          xs.reverse ++ [true, false] ++ registerBits (p :: post') [] := by
      rw [registerBits_cons, List.replicate_succ']
      simp
    exact frame_congr hhd (tape_congr (by rw [hL]) rfl rfl)

/-- Traverse a safe segment and a two-blank gate to return from the zero branch
without changing the tape. -/
theorem decZeroReturn (retZ delBegin delTest readZero : Q)
    (hretZ0 : rows retZ false = ⟨false, .right, some delBegin⟩)
    (hretZ1 : rows retZ true = ⟨true, .right, some retZ⟩)
    (hdelB0 : rows delBegin false = ⟨false, .right, some readZero⟩)
    (hdelB1 : rows delBegin true = ⟨true, .left, some delTest⟩)
    (hdelT0 : rows delTest false = ⟨false, .right, some retZ⟩)
    {xs : List Bool} (hsafe : SafeRight xs)
    (L R : List Bool) (nextCur : Bool) (head : ℤ) :
    ∃ k : ℕ, 0 < k ∧
      replay rows k (frame retZ (head) (withRightPrefix L xs false (false :: nextCur :: R))) =
      (frame readZero (head + xs.length + 2) (⟨false :: false :: (xs.reverse ++ L), nextCur, R⟩)) := by
  induction hsafe generalizing L head with
  | nil =>
    refine ⟨2, by omega, ?_⟩
    simp only [withRightPrefix, List.length_nil, List.reverse_nil, List.nil_append,
      replay_succ, replay_zero, replayStep, frame, hretZ0, hdelB0,
      Zipper.applyAction, List.headD_cons, List.tail_cons]
    congr 1
    omega
  | @cons_true xs' h' ih =>
    have h1 :
        replayStep rows (frame retZ (head) (withRightPrefix L (true :: xs') false (false :: nextCur :: R))) =
        (frame retZ (head + 1) (withRightPrefix (true :: L) xs' false (false :: nextCur :: R))) := by
      cases xs' with
      | nil =>
        simp only [withRightPrefix, List.nil_append,
          replayStep, frame, hretZ1, Zipper.applyAction, List.headD_cons, List.tail_cons]
      | cons y ys =>
        simp only [withRightPrefix, List.cons_append,
          replayStep, frame, hretZ1, Zipper.applyAction, List.headD_cons, List.tail_cons]
    rcases ih (true :: L) (head + 1) with ⟨k', _, hk'⟩
    refine ⟨1 + k', by omega, ?_⟩
    rw [replay_add, replay_one, h1, hk']
    exact frame_congr (by simp; omega)
      (tape_congr (by simp [List.reverse_cons, List.append_assoc]) rfl rfl)
  | @cons_false_true xs' h' ih =>
    have h4 :
        replay rows 4 (frame retZ (head) (withRightPrefix L (false :: true :: xs') false (false :: nextCur :: R))) =
        (frame retZ (head + 2) (withRightPrefix (true :: false :: L) xs' false (false :: nextCur :: R))) := by
      cases xs' with
      | nil =>
        simp only [withRightPrefix,
          List.cons_append, List.nil_append,
          replay_succ, replay_zero, replayStep, frame, hretZ0, hdelB1, hdelT0, hretZ1,
          Zipper.applyAction, List.headD_cons, List.tail_cons]
        congr 1
        omega
      | cons y ys =>
        simp only [withRightPrefix, List.cons_append,
          replay_succ, replay_zero, replayStep, frame, hretZ0, hdelB1, hdelT0, hretZ1,
          Zipper.applyAction, List.headD_cons, List.tail_cons]
        congr 1
        omega
    rcases ih (true :: false :: L) (head + 2) with ⟨k', _, hk'⟩
    refine ⟨4 + k', by omega, ?_⟩
    rw [replay_add, h4, hk']
    exact frame_congr (by simp; omega)
      (tape_congr (by simp [List.reverse_cons, List.append_assoc]) rfl rfl)

end OpenTuring.RegisterMachine.UnaryProtocol
