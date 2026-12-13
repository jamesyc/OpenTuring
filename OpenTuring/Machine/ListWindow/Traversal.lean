/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT

-/
module
public import OpenTuring.Machine.ListWindow

/-! Fast traversal of address paths and scan padding inside a bounded tape window. -/

@[expose] public section
namespace OpenTuring.Machine.ListWindow

variable {Q : Type v}

/-- Fast-path leftward address traversal (provably identical to `run`, avoiding `++`
re-allocation). -/
def follow (transition : Q → Bool → Bool × Bool × Option Q) (stop : Q → List Bool → Bool)
    (resume : Nat → Q → List Bool → List Bool → Option (Q × List Bool × List Bool))
    (padding : List Bool) :
    List Bool → Nat → Q → List Bool → Option (Q × List Bool × List Bool)
  | bit :: path, f + 1, q, b :: right =>
    if stop q (bit :: path ++ padding) then some (q, bit :: path ++ padding, b :: right)
    else
      match transition q b with
      | (w, false, some next) => follow transition stop resume padding path f next (bit :: w :: right)
      | _ => resume (f + 1) q (bit :: path ++ padding) (b :: right)
  | path, f, q, right => resume f q (path ++ padding) right

theorem follow_eq (transition : Q → Bool → Bool × Bool × Option Q) (stop : Q → List Bool → Bool)
    (resume : Nat → Q → List Bool → List Bool → Option (Q × List Bool × List Bool))
    (hr : resume =
      run transition stop) (padding path : List Bool) (f : Nat) (q : Q) (right : List Bool) :
    follow transition stop resume padding path f q right = run transition stop f q (path ++ padding) right := by
  subst hr
  induction path generalizing f q right with
  | nil => rfl
  | cons bit path ih =>
    cases f with
    | zero => rfl
    | succ f =>
      cases right with
      | nil => rfl
      | cons b right =>
        by_cases hs : stop q (bit :: (path ++ padding)) = true
        · simp [follow, run, hs]
        · cases htr : transition q b with
          | mk w rest =>
            obtain ⟨rightward, nxt⟩ := rest
            cases rightward with
            | true => simp [follow, hs, htr]
            | false =>
              cases nxt with
              | none => simp [follow, hs, htr]
              | some next =>
                simpa [follow, run, step, hs, htr] using ih f next (bit :: w :: right)

/-- Leftward padding-skipping theorem for selector states with `on1 = (true, .L, q)`. -/
theorem run_leftPadding (transition : Q → Bool → Bool × Bool × Option Q) (q : Q)
    (hrow : transition q true = (true, false, some q)) (n f : Nat) (right : List Bool) :
    run transition (fun _ l => l.isEmpty) (n + f + 1) q (List.replicate n true) (true :: right) =
      some (q, [], List.replicate (n + 1) true ++ right) := by
  induction n generalizing right with
  | zero => simp [run]
  | succ n ih =>
    have hstep :
        run transition (fun _ l => l.isEmpty) (n + 1 + f + 1) q (List.replicate (n +
          1) true) (true :: right) =
          run transition (fun _ l => l.isEmpty) (n + f +
            1) q (List.replicate n true) (true :: true :: right) := by
      have hadd : n + 1 + f + 1 = (n + f + 1) + 1 := by omega
      rw [hadd]
      simp [run, step, hrow, List.replicate_succ]
    rw [hstep, ih (true :: right)]
    have hrep : List.replicate (n + 1) true ++ (true :: right) =
        List.replicate (n + 2) true ++ right := by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
    rw [hrep]

/-- Rightward padding-skipping theorem for return scanners with `on1 = (true, .R, q)`. -/
theorem run_rightPadding (transition : Q → Bool → Bool × Bool × Option Q) (q : Q)
    (hrow : transition q true = (true, true, some q))
    (stop : Q → List Bool → Bool) (hlive : ∀ l, stop q l = false) (n f : Nat)
    (left right : List Bool) :
    run transition stop (n + f) q left (List.replicate n true ++ right) =
      run transition stop f q (List.replicate n true ++ left) right := by
  induction n generalizing left with
  | zero => simp
  | succ n ih =>
    have hadd : n + 1 + f = (n + f) + 1 := by omega
    rw [hadd, List.replicate_succ, List.cons_append]
    simp only [run, hlive, Bool.false_eq_true, ↓reduceIte, step, hrow]
    rw [ih (true :: left)]
    have hrep : List.replicate n true ++ (true :: left) = true :: List.replicate n true ++ left :=
      by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ', List.replicate_succ]
    rw [hrep]

end OpenTuring.Machine.ListWindow
