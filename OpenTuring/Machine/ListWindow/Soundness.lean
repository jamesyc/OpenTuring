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
public import OpenTuring.Machine.PartialRun

/-! A finite list-window replay gives a run on the whole tape once each
interior step agrees with the supplied machine semantics. -/

@[expose] public section

namespace OpenTuring.Machine.ListWindow

open OpenTuring.PartialRun (advance advance_succ_left)

variable {Q : Type v} {C : Type u}
variable {transition : Q → Bool → Bool × Bool × Option Q}
variable {config : Q → List Bool → Bool → List Bool → C}
variable {next : C → Option C}

/-- A path of exactly the given number of interpreted transitions. -/
inductive Path (edge : C → C → Prop) : Nat → C → C → Prop
  | nil (c) : Path edge 0 c c
  | cons {k first middle finish} :
      edge first middle → Path edge k middle finish → Path edge (k + 1) first finish

/-- Interpret a path in a reflexive reachability relation. -/
theorem Path.reach {edge reach : C → C → Prop} {k : Nat} {first finish : C}
    (path : Path edge k first finish) (refl : ∀ c, reach c c)
    (prepend : ∀ {a b c}, edge a b → reach b c → reach a c) :
    reach first finish := by
  induction path with
  | nil c => exact refl c
  | cons moved _ ih => exact prepend moved ih

theorem Path.firstStep {edge : C → C → Prop} {k : Nat} {first finish : C}
    (path : Path edge k first finish) (positive : 0 < k) :
    ∃ middle count, edge first middle ∧ Path edge count middle finish := by
  cases path with
  | nil _ => exact absurd positive (Nat.not_lt_zero _)
  | cons moved rest => exact ⟨_, _, moved, rest⟩

private theorem Path.advance_eq {k : Nat} {first finish : C}
    (path : Path (fun a b => next a = some b) k first finish) :
    advance next first k = some finish := by
  induction path with
  | nil _ => rfl
  | cons moved _ ih => rw [advance_succ_left, moved]; exact ih

/-- Agreement with one active window step when both scanned cells are inside the window. -/
def InteriorEdge (transition : Q → Bool → Bool × Bool × Option Q)
    (config : Q → List Bool → Bool → List Bool → C) (edge : C → C → Prop) : Prop :=
  ∀ {q q' left left' bit bit' rest rest'},
    step transition q left (bit :: rest) = some (some q', left', bit' :: rest') →
      edge (config q left bit rest) (config q' left' bit' rest')

abbrev InteriorStep (transition : Q → Bool → Bool × Bool × Option Q)
    (config : Q → List Bool → Bool → List Bool → C) (next : C → Option C) : Prop :=
  InteriorEdge transition config (fun a b => next a = some b)

variable {edge : C → C → Prop}

/-- A result of the stop-driven run satisfies the stop test, even at an empty right edge. -/
theorem run_stop {stop : Q → List Bool → Bool} {fuel : Nat} {q q' : Q}
    {left right left' right' : List Bool}
    (ran : run transition stop fuel q left right = some (q', left', right')) :
    stop q' left' = true := by
  induction fuel generalizing q left right with
  | zero => simp [run] at ran
  | succ fuel ih =>
    unfold run at ran
    by_cases hit : stop q left = true
    · simp only [hit, ite_true, Option.some.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl, rfl⟩ := ran
      exact hit
    · rw [ite_eq_right hit] at ran
      cases moved : step transition q left right with
      | none => simp [moved] at ran
      | some result =>
        obtain ⟨state, _, _⟩ := result
        cases state with
        | none => simp [moved] at ran
        | some q₁ =>
          simp only [moved] at ran
          exact ih ran

theorem run1_stop {stop : Q → List Bool → Bool} {fuel : Nat} {q q' : Q}
    {left right left' right' : List Bool}
    (ran : run1 transition stop fuel q left right = some (q', left', right')) :
    stop q' left' = true := by
  unfold run1 at ran
  cases moved : step transition q left right with
  | none => simp [moved] at ran
  | some result =>
    obtain ⟨state, _, _⟩ := result
    cases state with
    | none => simp [moved] at ran
    | some q₁ =>
      simp only [moved] at ran
      exact run_stop ran

/-- A successful stop with a scanned cell gives a finite run to that configuration. -/
theorem run_path (sound : InteriorEdge transition config edge)
    {stop : Q → List Bool → Bool} {fuel : Nat}
    {q q' : Q} {left left' : List Bool} {bit bit' : Bool} {rest rest' : List Bool}
    (ran : run transition stop fuel q left (bit :: rest) = some (q', left', bit' :: rest')) :
    ∃ k < fuel, stop q' left' = true ∧
      Path edge k (config q left bit rest) (config q' left' bit' rest') := by
  induction fuel generalizing q left bit rest with
  | zero => simp [run] at ran
  | succ fuel ih =>
    by_cases hit : stop q left = true
    · simp only [run, hit, ite_true, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at ran
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ran
      exact ⟨0, Nat.zero_lt_succ _, hit, .nil _⟩
    · unfold run at ran
      rw [ite_eq_right hit] at ran
      cases moved : step transition q left (bit :: rest) with
      | none => simp [moved] at ran
      | some result =>
        obtain ⟨state, left₁, right₁⟩ := result
        cases state with
        | none => simp [moved] at ran
        | some q₁ =>
          simp only [moved] at ran
          cases right₁ with
          | nil => exact absurd ran (run_empty_ne_cons transition stop fuel q₁ left₁)
          | cons bit₁ rest₁ =>
            obtain ⟨k, bound, stopped, reach⟩ := ih ran
            exact ⟨k + 1, Nat.succ_lt_succ bound, stopped,
              .cons (sound moved) reach⟩

/-- Forcing an initial step gives a strictly positive run to the stop. -/
theorem run1_path (sound : InteriorEdge transition config edge)
    {stop : Q → List Bool → Bool} {fuel : Nat}
    {q q' : Q} {left left' : List Bool} {bit bit' : Bool} {rest rest' : List Bool}
    (ran : run1 transition stop fuel q left (bit :: rest) = some (q', left', bit' :: rest')) :
    ∃ k, 0 < k ∧ k ≤ fuel ∧ stop q' left' = true ∧
      Path edge k (config q left bit rest) (config q' left' bit' rest') := by
  unfold run1 at ran
  cases moved : step transition q left (bit :: rest) with
  | none => simp [moved] at ran
  | some result =>
    obtain ⟨state, left₁, right₁⟩ := result
    cases state with
    | none => simp [moved] at ran
    | some q₁ =>
      simp only [moved] at ran
      cases right₁ with
      | nil => exact absurd ran (run_empty_ne_cons transition stop fuel q₁ left₁)
      | cons bit₁ rest₁ =>
        obtain ⟨k, bound, stopped, reach⟩ := run_path (config := config) (edge := edge) sound ran
        exact ⟨k + 1, Nat.zero_lt_succ _, bound, stopped,
          .cons (sound moved) reach⟩

/-- The accepting halting check gives a run up to the source of a terminal transition.
The terminal law may express an undefined step or an explicit transition to a halt state. -/
theorem runHalt_path (sound : InteriorEdge transition config edge)
    {terminal : C → Prop}
    (terminalStep : ∀ {q left bit rest left' right'},
      step transition q left (bit :: rest) = some (none, left', right') →
        terminal (config q left bit rest))
    {fuel : Nat} {q : Q} {left : List Bool} {bit : Bool} {rest : List Bool}
    (halted : runHalt transition fuel q left (bit :: rest) = true) :
    ∃ k < fuel, ∃ finish, Path edge k (config q left bit rest) finish ∧ terminal finish := by
  induction fuel generalizing q left bit rest with
  | zero => simp [runHalt] at halted
  | succ fuel ih =>
    unfold runHalt at halted
    cases moved : step transition q left (bit :: rest) with
    | none => simp [moved] at halted
    | some result =>
      obtain ⟨state, left₁, right₁⟩ := result
      cases state with
      | none => exact ⟨0, Nat.zero_lt_succ _, _, .nil _, terminalStep moved⟩
      | some q₁ =>
        simp only [moved] at halted
        cases right₁ with
        | nil => rw [runHalt_empty] at halted; contradiction
        | cons bit₁ rest₁ =>
          obtain ⟨k, bound, finish, reach, stopped⟩ := ih halted
          exact ⟨k + 1, Nat.succ_lt_succ bound, finish,
            .cons (sound moved) reach, stopped⟩

/-- A successful stop gives a counted run of the partial transition function. -/
theorem run_sound (sound : InteriorStep transition config next)
    {stop : Q → List Bool → Bool} {fuel : Nat}
    {q q' : Q} {left left' : List Bool} {bit bit' : Bool} {rest rest' : List Bool}
    (ran : run transition stop fuel q left (bit :: rest) = some (q', left', bit' :: rest')) :
    ∃ k < fuel, stop q' left' = true ∧
      advance next (config q left bit rest) k = some (config q' left' bit' rest') := by
  obtain ⟨k, bound, stopped, path⟩ :=
    run_path (config := config) (edge := fun a b => next a = some b) sound ran
  exact ⟨k, bound, stopped, path.advance_eq⟩

/-- Forcing the first step yields a positive-length run of the partial transition function. -/
theorem run1_sound (sound : InteriorStep transition config next)
    {stop : Q → List Bool → Bool} {fuel : Nat}
    {q q' : Q} {left left' : List Bool} {bit bit' : Bool} {rest rest' : List Bool}
    (ran : run1 transition stop fuel q left (bit :: rest) = some (q', left', bit' :: rest')) :
    ∃ k, 0 < k ∧ k ≤ fuel ∧ stop q' left' = true ∧
      advance next (config q left bit rest) k = some (config q' left' bit' rest') := by
  obtain ⟨k, positive, bound, stopped, path⟩ :=
    run1_path (config := config) (edge := fun a b => next a = some b) sound ran
  exact ⟨k, positive, bound, stopped, path.advance_eq⟩

/-- The halting replay stops immediately before the terminal transition. -/
theorem runHalt_sound (sound : InteriorStep transition config next)
    {terminal : C → Prop}
    (terminalStep : ∀ {q left bit rest left' right'},
      step transition q left (bit :: rest) = some (none, left', right') →
        terminal (config q left bit rest))
    {fuel : Nat} {q : Q} {left : List Bool} {bit : Bool} {rest : List Bool}
    (halted : runHalt transition fuel q left (bit :: rest) = true) :
    ∃ k < fuel, ∃ finish, advance next (config q left bit rest) k = some finish ∧ terminal finish := by
  obtain ⟨k, bound, finish, path, stopped⟩ :=
    runHalt_path (config := config) (edge := fun a b => next a = some b) sound terminalStep halted
  exact ⟨k, bound, finish, path.advance_eq, stopped⟩

end OpenTuring.Machine.ListWindow
