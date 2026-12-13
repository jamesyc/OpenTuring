/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT

-/
module

public import OpenTuring.Machine.Binary.Terminal
public import OpenTuring.Machine.ListWindow.Soundness

/-! Lift a finite list-window replay to the terminal-row zipper on a tape
with arbitrary exterior cells. -/

@[expose] public section

namespace OpenTuring.Machine.Binary.Terminal.Window

open OpenTuring.Machine.Binary.Terminal

/-- The complemented tail of the tree path, padded with ones to the window width. -/
def treeWinL (width : Nat) (path : List Bool) : List Bool :=
  ((path.drop 1).take width).map (!·) ++ List.replicate (width - (path.drop 1).length) true

/-- The complemented first bit followed by the guard at the right of the window. -/
def treeWinR (guard path : List Bool) : List Bool :=
  (!path.headD false) :: guard

theorem treeWinL_length (width : Nat) (path : List Bool) : (treeWinL width path).length = width := by
  simp only [treeWinL, List.length_append, List.length_map, List.length_take, List.length_replicate]
  omega

def transition {N : Nat} (M : TM N) (q : Fin N) (b : Bool) : Bool × Bool × Option (Fin N) :=
  let row := M.trans q b
  (row.write, match row.dir with | .right => true | .left => false, row.next)

abbrev twStep {N : Nat} (M : TM N) := OpenTuring.Machine.ListWindow.step (transition M)

abbrev twRun {N : Nat} (M : TM N) := OpenTuring.Machine.ListWindow.run (transition M)

abbrev twRun1 {N : Nat} (M : TM N) := OpenTuring.Machine.ListWindow.run1 (transition M)

abbrev twRunHalt {N : Nat} (M : TM N) := OpenTuring.Machine.ListWindow.runHalt (transition M)

variable {N : Nat}

@[simp] theorem twStep_nil (M : TM N) (q : Fin N) (left : List Bool) :
    twStep M q left [] = none := rfl

theorem twStep_cons (M : TM N) (q : Fin N) (left : List Bool) (bit : Bool) (rest : List Bool) :
    twStep M q left (bit :: rest) =
      match (M.trans q bit).dir with
      | .right => some ((M.trans q bit).next, (M.trans q bit).write :: left, rest)
      | .left => match left with
        | [] => none
        | a :: tail => some ((M.trans q bit).next, tail, a :: (M.trans q bit).write :: rest) := by
  cases row : M.trans q bit with
  | mk write direction next =>
    cases direction <;> cases left <;> simp [twStep, OpenTuring.Machine.ListWindow.step, transition, row]

@[simp] theorem twRun_zero (M : TM N) (stop : Fin N → List Bool → Bool) (q : Fin N)
    (left right : List Bool) : twRun M stop 0 q left right = none := rfl

theorem twRun_succ (M : TM N) (stop : Fin N → List Bool → Bool) (fuel : Nat) (q : Fin N)
    (left right : List Bool) :
    twRun M stop (fuel + 1) q left right =
      if stop q left then some (q, left, right)
      else match twStep M q left right with
        | some (some next, left', right') => twRun M stop fuel next left' right'
        | _ => none := by
  by_cases hit : stop q left <;>
    cases step : twStep M q left right <;>
    simp [twRun, OpenTuring.Machine.ListWindow.run, hit, step]
  rename_i result
  rcases result with ⟨next, _, _⟩
  cases next <;> rfl

theorem twRun1_eq (M : TM N) (stop : Fin N → List Bool → Bool) (fuel : Nat) (q : Fin N)
    (left right : List Bool) :
    twRun1 M stop fuel q left right =
      match twStep M q left right with
      | some (some next, left', right') => twRun M stop fuel next left' right'
      | _ => none := by
  cases step : twStep M q left right with
  | none => simp [twRun1, OpenTuring.Machine.ListWindow.run1, step]
  | some result =>
    rcases result with ⟨next, _, _⟩
    cases next <;> simp [twRun1, OpenTuring.Machine.ListWindow.run1, step]

@[simp] theorem twRunHalt_zero (M : TM N) (q : Fin N) (left right : List Bool) :
    twRunHalt M 0 q left right = false := rfl

theorem twRunHalt_succ (M : TM N) (fuel : Nat) (q : Fin N) (left right : List Bool) :
    twRunHalt M (fuel + 1) q left right =
      match twStep M q left right with
      | some (none, _, _) => true
      | some (some next, left', right') => twRunHalt M fuel next left' right'
      | none => false := by
  cases step : twStep M q left right with
  | none => simp [twRunHalt, OpenTuring.Machine.ListWindow.runHalt, step]
  | some result =>
    rcases result with ⟨next, _, _⟩
    cases next <;> simp [twRunHalt, OpenTuring.Machine.ListWindow.runHalt, step]

/-- Soundness of a single `twStep` lifted to arbitrary outer tapes `(L, R)`. -/
theorem twStep_sound {N : ℕ} (M : TM N) (W : ℕ) (base : ℤ) (L R : List Bool)
    {q : Fin N} {wl c_rs : List Bool} {q' : Option (Fin N)} {wl' wr' : List Bool}
    (hstep : twStep M q wl c_rs = some (q', wl', wr')) :
    ∃ c rs, c_rs = c :: rs ∧
      match q', wr' with
      | none, _ =>
        (M.zstep ⟨some q, base + (wl.length : ℤ) - (W : ℤ), ⟨wl ++ L, c, rs ++ R⟩⟩).IsHalted
      | some qn, c' :: rs' =>
        M.zstep ⟨some q, base + (wl.length : ℤ) - (W : ℤ), ⟨wl ++ L, c, rs ++ R⟩⟩ =
          ⟨some qn, base + (wl'.length : ℤ) - (W : ℤ), ⟨wl' ++ L, c', rs' ++ R⟩⟩
      | some _, [] => True := by
  cases c_rs with
  | nil => simp [twStep, OpenTuring.Machine.ListWindow.step] at hstep
  | cons c rs =>
    refine ⟨c, rs, rfl, ?_⟩
    unfold twStep OpenTuring.Machine.ListWindow.step at hstep
    unfold transition at hstep
    dsimp only at hstep
    cases htr : M.trans q c with
    | mk w d nxt =>
      rw [htr] at hstep
      cases d with
      | right =>
        simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl⟩
        cases nxt with
        | none =>
          simp [TM.zstep, htr, ZConfig.IsHalted]
        | some qn =>
          cases rs with
          | nil => trivial
          | cons c' rs' =>
            simp only [TM.zstep, htr, Zipper.step, Zipper.write, Zipper.move, Zipper.moveRight,
              List.cons_append, List.headD_cons, List.tail_cons, displacement]
            exact ZConfig.ext rfl (by dsimp only; simp; omega) rfl
      | left =>
        cases wl with
        | nil => simp at hstep
        | cons a ls =>
          simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl⟩
          cases nxt with
          | none =>
            simp [TM.zstep, htr, ZConfig.IsHalted]
          | some qn =>
            simp only [TM.zstep, htr, Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft,
              List.cons_append, List.headD_cons, List.tail_cons, displacement]
            exact ZConfig.ext rfl (by dsimp only; simp; omega) rfl

private def exteriorConfig (W : Nat) (base : Int) (L R : List Bool)
    (q : Fin N) (left : List Bool) (bit : Bool) (rest : List Bool) : ZConfig N :=
  ⟨some q, base + (left.length : Int) - (W : Int), ⟨left ++ L, bit, rest ++ R⟩⟩

private theorem interiorStep (M : TM N) (W : Nat) (base : Int) (L R : List Bool) :
    OpenTuring.Machine.ListWindow.InteriorStep (transition M) (exteriorConfig W base L R)
      (fun c => some (M.zstep c)) := by
  intro q q' left left' bit bit' rest rest' step
  obtain ⟨_, _, scanned, result⟩ := twStep_sound M W base L R step
  cases scanned
  exact congrArg some result

private theorem terminalStep (M : TM N) (W : Nat) (base : Int) (L R : List Bool)
    {q : Fin N} {left : List Bool} {bit : Bool} {rest left' right' : List Bool}
    (step : twStep M q left (bit :: rest) = some (none, left', right')) :
    (M.zstep (exteriorConfig W base L R q left bit rest)).IsHalted := by
  obtain ⟨_, _, scanned, halted⟩ := twStep_sound M W base L R step
  cases scanned
  exact halted

private theorem advance_zstep (M : TM N) (k : Nat) (c : ZConfig N) :
    OpenTuring.PartialRun.advance (fun s => some (M.zstep s)) c k = some (M.zsteps k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [OpenTuring.PartialRun.advance_succ_left, TM.zsteps_succ]
    exact ih (M.zstep c)

/-- Soundness of `twRun` lifted to arbitrary outer tapes `(L, R)`. -/
theorem twRun_sound {N : ℕ} (M : TM N) (W : ℕ) (base : ℤ) (L R : List Bool)
    (stop : Fin N → List Bool → Bool) (f : ℕ)
    {q q' : Fin N} {wl wl' : List Bool} {c c' : Bool} {rs rs' : List Bool}
    (hrun : twRun M stop f q wl (c :: rs) = some (q', wl', c' :: rs')) :
    ∃ k : ℕ,
      M.zsteps k ⟨some q, base + (wl.length : ℤ) - (W : ℤ), ⟨wl ++ L, c, rs ++ R⟩⟩ =
        ⟨some q', base + (wl'.length : ℤ) - (W : ℤ), ⟨wl' ++ L, c', rs' ++ R⟩⟩ := by
  obtain ⟨k, _, _, reach⟩ := OpenTuring.Machine.ListWindow.run_sound
    (config := exteriorConfig W base L R) (next := fun c => some (M.zstep c))
    (interiorStep M W base L R) hrun
  exact ⟨k, by simpa only [advance_zstep, Option.some.injEq, exteriorConfig] using reach⟩

/-- Soundness of `twRun1` with a strictly positive step count. -/
theorem twRun1_sound {N : ℕ} (M : TM N) (W : ℕ) (base : ℤ) (L R : List Bool)
    (stop : Fin N → List Bool → Bool) (f : ℕ)
    {q q' : Fin N} {wl wl' : List Bool} {c c' : Bool} {rs rs' : List Bool}
    (hrun : twRun1 M stop f q wl (c :: rs) = some (q', wl', c' :: rs')) :
    ∃ k : ℕ, 0 < k ∧
      M.zsteps k ⟨some q, base + (wl.length : ℤ) - (W : ℤ), ⟨wl ++ L, c, rs ++ R⟩⟩ =
        ⟨some q', base + (wl'.length : ℤ) - (W : ℤ), ⟨wl' ++ L, c', rs' ++ R⟩⟩ := by
  obtain ⟨k, positive, _, _, reach⟩ :=
    OpenTuring.Machine.ListWindow.run1_sound
      (config := exteriorConfig W base L R) (next := fun c => some (M.zstep c))
      (interiorStep M W base L R) hrun
  exact ⟨k, positive, by simpa only [advance_zstep, Option.some.injEq, exteriorConfig] using reach⟩

/-- Soundness of `twRunHalt` lifted to arbitrary outer tapes `(L, R)`. -/
theorem twRunHalt_sound {N : ℕ} (M : TM N) (W : ℕ) (base : ℤ) (L R : List Bool)
    (f : ℕ) {q : Fin N} {wl : List Bool} {c : Bool} {rs : List Bool}
    (hh : twRunHalt M f q wl (c :: rs) = true) :
    ∃ k : ℕ,
      (M.zsteps k ⟨some q, base + (wl.length : ℤ) - (W : ℤ), ⟨wl ++ L, c, rs ++ R⟩⟩).IsHalted := by
  obtain ⟨k, _, finish, reach, stopped⟩ :=
    OpenTuring.Machine.ListWindow.runHalt_sound
      (config := exteriorConfig W base L R) (next := fun c => some (M.zstep c))
      (terminal := fun c => (M.zstep c).IsHalted)
      (interiorStep M W base L R) (terminalStep M W base L R) hh
  have arrived : M.zsteps k (exteriorConfig W base L R q wl c rs) = finish := by
    simpa only [advance_zstep, Option.some.injEq] using reach
  refine ⟨k + 1, ?_⟩
  change (M.zsteps (k + 1) (exteriorConfig W base L R q wl c rs)).IsHalted
  rwa [TM.zsteps_succ', arrived]

end OpenTuring.Machine.Binary.Terminal.Window
