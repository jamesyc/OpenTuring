/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OpenTuring.Machine.Binary.Terminal.Transition
public import Mathlib.Data.Int.Basic

/-! Binary transition tables that retain the write and move of a terminal row.
Once the terminal row has been performed, the run stutters. -/

@[expose] public section

namespace OpenTuring.Machine.Binary.Terminal

@[simp] def displacement : Direction → Int
  | .left => -1
  | .right => 1

/-- Bi-infinite binary tape (`false` = `0` = blank, `true` = `1`). -/
abbrev Tape : Type := ℤ → Bool

namespace Tape

/-- All-blank (`false` / `0`) initial tape. -/
def blank : Tape := fun _ => false

@[simp] theorem blank_apply (i : ℤ) : blank i = false := rfl

/-- Update a single tape cell at `pos` to `val`. -/
def write (t : Tape) (pos : ℤ) (val : Bool) : Tape :=
  fun i => if i = pos then val else t i

@[simp] theorem write_self (t : Tape) (pos : ℤ) (val : Bool) :
    write t pos val pos = val := by
  simp [write]

theorem write_ne (t : Tape) {pos i : ℤ} (val : Bool) (h : i ≠ pos) :
    write t pos val i = t i := by
  simp [write, h]


end Tape

/-! ## Configurations and Canonical Step Semantics -/

/-- Instantaneous configuration of an `N`-state, 2-symbol Turing machine.
- `state = some q`: running in state `q : Fin N`.
- `state = none`: halted (`HALT`). -/
@[ext] structure Config (N : ℕ) : Type where
  state : Option (Fin N)
  head : ℤ
  tape : Tape

namespace Config

/-- Predicate stating that a configuration is in the `HALT` state. -/
def IsHalted {N : ℕ} (c : Config N) : Prop := c.state = none

instance instDecidableIsHalted {N : ℕ} (c : Config N) : Decidable c.IsHalted :=
  inferInstanceAs (Decidable (c.state = none))

/-- Standard Busy Beaver initial configuration: state `0`, head `0`, all-`false` tape. -/
def init {N : ℕ} [NeZero N] : Config N :=
  ⟨some 0, 0, Tape.blank⟩

@[simp] theorem not_isHalted_init {N : ℕ} [NeZero N] : ¬ (Config.init (N := N)).IsHalted := by
  simp [Config.init, IsHalted]


end Config

namespace TM

variable {N : ℕ}

/-- Single step of Turing machine `M`. Halted configurations (`state = none`) stutter unchanged. -/
def step (M : TM N) (c : Config N) : Config N :=
  match c.state with
  | none => c
  | some q =>
    let t := M.trans q (c.tape c.head)
    { state := t.next
      head := c.head + displacement t.dir
      tape := Tape.write c.tape c.head t.write }

/-- Execute `k` steps of `M` starting from configuration `c`. -/
def steps (M : TM N) : ℕ → Config N → Config N
  | 0, c => c
  | k + 1, c => M.steps k (M.step c)

/-- Multi-step reachability: `c₂` is reached from `c₁` in finitely many steps of `M`. -/
def Reaches (M : TM N) (c₁ c₂ : Config N) : Prop :=
  ∃ k : ℕ, M.steps k c₁ = c₂

/-- `M` is halted after `k` steps from configuration `c`. -/
def HaltsIn (M : TM N) (k : ℕ) (c : Config N) : Prop :=
  (M.steps k c).IsHalted

/-- `M` eventually halts when started from configuration `c`. -/
def HaltsFrom (M : TM N) (c : Config N) : Prop :=
  ∃ k : ℕ, (M.steps k c).IsHalted

/-- Standard Busy Beaver halting predicate: `M` halts from the all-blank tape in state `0`. -/
def Halts [NeZero N] (M : TM N) : Prop :=
  M.HaltsFrom Config.init

/-! ### Basic Multi-Step Algebra & Halt Preservation -/

@[simp] theorem step_halted (M : TM N) {c : Config N} (h : c.IsHalted) : M.step c = c := by
  dsimp [Config.IsHalted] at h
  simp [step, h]


@[simp] theorem steps_zero (M : TM N) (c : Config N) : M.steps 0 c = c := rfl

@[simp] theorem steps_one (M : TM N) (c : Config N) : M.steps 1 c = M.step c := rfl

theorem steps_succ (M : TM N) (k : ℕ) (c : Config N) :
    M.steps (k + 1) c = M.steps k (M.step c) := rfl

theorem steps_add (M : TM N) (a b : ℕ) (c : Config N) :
    M.steps (a + b) c = M.steps b (M.steps a c) := by
  induction a generalizing c with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, steps_succ, ih, steps_succ]

theorem steps_succ' (M : TM N) (k : ℕ) (c : Config N) :
    M.steps (k + 1) c = M.step (M.steps k c) := by
  rw [steps_add, steps_one]

@[simp] theorem steps_halted (M : TM N) {c : Config N} (h : c.IsHalted) (k : ℕ) :
    M.steps k c = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [steps_succ, step_halted M h, ih]

theorem steps_eq_of_halted_le (M : TM N) {c : Config N} {m k : ℕ}
    (hm : (M.steps m c).IsHalted) (hle : m ≤ k) :
    M.steps k c = M.steps m c := by
  have hk : k = m + (k - m) := by omega
  rw [hk, steps_add, steps_halted M hm]

theorem isHalted_steps_mono (M : TM N) {c : Config N} {m k : ℕ}
    (hm : (M.steps m c).IsHalted) (hle : m ≤ k) :
    (M.steps k c).IsHalted := by
  rw [steps_eq_of_halted_le M hm hle]
  exact hm

theorem Reaches.refl (M : TM N) (c : Config N) : M.Reaches c c :=
  ⟨0, rfl⟩

theorem Reaches.step (M : TM N) (c : Config N) : M.Reaches c (M.step c) :=
  ⟨1, rfl⟩

theorem Reaches.of_steps (M : TM N) (k : ℕ) (c : Config N) : M.Reaches c (M.steps k c) :=
  ⟨k, rfl⟩

theorem Reaches.trans {M : TM N} {c₁ c₂ c₃ : Config N}
    (h₁ : M.Reaches c₁ c₂) (h₂ : M.Reaches c₂ c₃) : M.Reaches c₁ c₃ := by
  rcases h₁ with ⟨k₁, rfl⟩
  rcases h₂ with ⟨k₂, rfl⟩
  exact ⟨k₁ + k₂, steps_add M k₁ k₂ c₁⟩

theorem haltsFrom_of_isHalted (M : TM N) {c : Config N} (h : c.IsHalted) : M.HaltsFrom c :=
  ⟨0, h⟩

theorem haltsFrom_iff_of_reaches {M : TM N} {c₁ c₂ : Config N} (h : M.Reaches c₁ c₂) :
    M.HaltsFrom c₁ ↔ M.HaltsFrom c₂ := by
  rcases h with ⟨k, rfl⟩
  constructor
  · rintro ⟨m, hm⟩
    by_cases hkm : k ≤ m
    · refine ⟨m - k, ?_⟩
      have heq : k + (m - k) = m := by omega
      rw [← steps_add, heq]
      exact hm
    · refine ⟨0, ?_⟩
      exact isHalted_steps_mono M (k := k) hm (by omega)
  · rintro ⟨m, hm⟩
    exact ⟨k + m, by rw [steps_add]; exact hm⟩

theorem haltsFrom_step_iff (M : TM N) (c : Config N) :
    M.HaltsFrom c ↔ M.HaltsFrom (M.step c) :=
  haltsFrom_iff_of_reaches (Reaches.step M c)

theorem haltsFrom_steps_iff (M : TM N) (k : ℕ) (c : Config N) :
    M.HaltsFrom c ↔ M.HaltsFrom (M.steps k c) :=
  haltsFrom_iff_of_reaches (Reaches.of_steps M k c)

theorem halts_iff_haltsFrom_of_reaches [NeZero N] {M : TM N} {c : Config N}
    (h : M.Reaches Config.init c) : M.Halts ↔ M.HaltsFrom c :=
  haltsFrom_iff_of_reaches h

end TM

end OpenTuring.Machine.Binary.Terminal
