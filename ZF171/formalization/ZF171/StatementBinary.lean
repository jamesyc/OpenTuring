module

public import OpenTuring.Machine.Binary

@[expose] public section

namespace ZF171

structure Action (Q : Type) where
  write : Bool
  direction : Turing.Dir
  next : Q
  deriving DecidableEq

structure Configuration (Q : Type) where
  state : Q
  tape : Turing.Tape Bool

abbrev Transition (Q : Type) := Q → Bool → Option (Action Q)

def step {Q : Type} (δ : Transition Q) (c : Configuration Q) :
    Option (Configuration Q) :=
  (δ c.state c.tape.head).map fun a =>
    ⟨a.next, (c.tape.write a.write).move a.direction⟩

/-- At time zero the initial configuration is present. Once absent it stays absent. -/
def execute {Q : Type} (δ : Transition Q) (start : Configuration Q) :
    Nat → Option (Configuration Q) :=
  Nat.rec (some start) (fun _ previous => previous.bind (step δ))

theorem execute_succ {Q : Type} (δ : Transition Q) (start : Configuration Q) (n : Nat) :
    execute δ start (n + 1) = (execute δ start n).bind (step δ) := rfl

/-- The published recursion and the shared partial runner describe the same execution. -/
theorem execute_eq_advance {Q : Type} (δ : Transition Q) (start : Configuration Q) (n : Nat) :
    execute δ start n = OpenTuring.PartialRun.advance (step δ) start n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [execute_succ, OpenTuring.PartialRun.advance_succ, ih]

/-- Interpret the published transition table in the reusable binary semantics. -/
def Transition.toBinary {Q : Type} (δ : Transition Q) : OpenTuring.Machine.Binary.Transition Q :=
  fun q read => (δ q read).map fun a => ⟨a.write, .ofTape a.direction, a.next⟩

def Configuration.toBinary {Q : Type} (c : Configuration Q) : OpenTuring.Machine.Binary.Configuration Q :=
  ⟨c.state, c.tape⟩

theorem step_toBinary {Q : Type} (δ : Transition Q) (c : Configuration Q) :
    (step δ c).map Configuration.toBinary = OpenTuring.Machine.Binary.step δ.toBinary c.toBinary := by
  cases h : δ c.state c.tape.head <;>
    simp [step, OpenTuring.Machine.Binary.step, Transition.toBinary, Configuration.toBinary, h]

theorem execute_toBinary {Q : Type} (δ : Transition Q) (c : Configuration Q) (n : Nat) :
    (execute δ c n).map Configuration.toBinary =
      OpenTuring.PartialRun.advance (OpenTuring.Machine.Binary.step δ.toBinary) c.toBinary n := by
  rw [execute_eq_advance]
  exact OpenTuring.PartialRun.advance_map Configuration.toBinary (step_toBinary δ) c n

theorem execute_none_iff {Q : Type} (δ : Transition Q) (start : Configuration Q) (n : Nat) :
    execute δ start n = none ↔ ∃ m < n, ∃ c, execute δ start m = some c ∧
      δ c.state c.tape.head = none := by
  have mapped (k : Nat) := execute_toBinary δ start k
  rw [← Option.map_eq_none_iff (f := Configuration.toBinary), mapped,
    OpenTuring.Machine.Binary.advance_none_iff]
  constructor
  · rintro ⟨m, hm, b, hb, stopped⟩
    rw [← mapped] at hb
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact ⟨m, hm, c, hc, Option.map_eq_none_iff.mp stopped⟩
  · rintro ⟨m, hm, c, hc, stopped⟩
    refine ⟨m, hm, c.toBinary, ?_, ?_⟩
    · rw [← mapped, hc]; rfl
    · simp [Transition.toBinary, Configuration.toBinary, stopped]

end ZF171
