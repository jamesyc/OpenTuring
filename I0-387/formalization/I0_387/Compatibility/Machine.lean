module
public import I0_387.Machine

/-! The published configuration type and its identification with the shared tape. -/
@[expose] public section
namespace I0451

structure Config where
  state : Nat
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

def bit (n : Nat) : Bool := n % 2 == 1

def push (b : Bool) (tail : Nat) : Nat := b.toNat + 2 * tail

def digit (table : Table) (index : Nat) : Nat :=
  table / 2048 ^ index % 2048

def row (table : Table) (q : Nat) (read : Bool) : Nat :=
  digit table (2 * q + read.toNat)

/-- Apply a known transition code to the current tape. -/
def move (code : Nat) (left right : Nat) : Config :=
  if bit (code / 2) then
    ⟨code / 4, push (bit code) left, right / 2⟩
  else
    ⟨code / 4, left / 2, push (bit left) (push (bit code) (right / 2))⟩

def step (table : Table) (c : Config) : Option Config :=
  match row table c.state (bit c.right) with
  | 0 => none
  | code + 1 => some (move code c.left c.right)

def run (table : Table) : Nat → Config → Option Config
  | 0, c => some c
  | k + 1, c => (step table c).bind (run table k)

def blank (state : Nat) : Config := ⟨state, 0, 0⟩

/-- A run halts when it reaches the first configuration with no next move. -/
def Halts (table : Table) (initial : Config) : Prop :=
  ∃ n c, run table n initial = some c ∧ step table c = none

end I0451

namespace I0_387

def blank : I0451.Config := I0451.blank 0

def blankHalts : Prop := I0451.Halts machine blank

private def toOffset (c : I0451.Config) : OpenTuring.Machine.Offset.Config := ⟨c.state, c.left, c.right⟩

private theorem step_toOffset (m : Nat) (c : I0451.Config) :
    (I0451.step m c).map toOffset = OpenTuring.Machine.Offset.step (format := .standard) ⟨m⟩ (toOffset c) := by
  unfold I0451.step OpenTuring.Machine.Offset.step
  change _ = match I0451.row m c.state (I0451.bit c.right) with
    | 0 => none
    | code+1 => some (OpenTuring.Machine.Offset.move code c.left c.right)
  cases I0451.row m c.state (I0451.bit c.right) with
  | zero => rfl
  | succ code =>
    by_cases h : I0451.bit (code / 2) = true
    · simp [I0451.move, OpenTuring.Machine.Offset.move, I0451.bit, OpenTuring.Machine.Offset.bit] at h ⊢
      simp [h, toOffset, I0451.push, OpenTuring.Machine.Offset.push]
    · simp [I0451.bit] at h
      simp [I0451.move, OpenTuring.Machine.Offset.move, I0451.bit, OpenTuring.Machine.Offset.bit,
        h, toOffset, I0451.push, OpenTuring.Machine.Offset.push]

private theorem run_toOffset (m n : Nat) (c : I0451.Config) :
    (I0451.run m n c).map toOffset =
      OpenTuring.PartialRun.advance (OpenTuring.Machine.Offset.step (format := .standard) ⟨m⟩) (toOffset c) n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [I0451.run, OpenTuring.PartialRun.advance, ← step_toOffset]
    cases I0451.step m c with
    | none => rfl
    | some d => exact ih d

theorem blankHalts_iff_offset : blankHalts ↔ offsetBlankHalts := by
  constructor
  · rintro ⟨n, c, ran, halted⟩
    exact ⟨n, toOffset c, (run_toOffset machine n blank).symm.trans (by simp [ran]),
      (step_toOffset machine c).symm.trans (by simp [halted])⟩
  · rintro ⟨n, c, ran, halted⟩
    rw [← show toOffset blank = offsetBlank from rfl, ← run_toOffset] at ran
    change (I0451.run machine n blank).map toOffset = some c at ran
    cases h : I0451.run machine n blank with
    | none => simp [h] at ran
    | some d =>
      have eq : toOffset d = c := by simpa [h] using ran
      refine ⟨n, d, h, ?_⟩
      have stop := (step_toOffset machine d).trans (eq ▸ halted)
      cases hstep : I0451.step machine d <;> simp_all

end I0_387
