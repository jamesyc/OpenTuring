/-
CGB2 finite-prefix execution and proof compilation.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see retained notice.
-/
module
public import OpenTuring.Calculus.CGB2.BeforeAX.Execution
public import OpenTuring.Calculus.CGB2.FiniteExecution
open OpenTuring.Encoding.Pairing

@[expose] public section

/-! # Uniform stack macros for the before-AX arrangement

`RunsToOrHalts` deliberately admits an earlier legitimate halt. No nonhalting
assumption and no bound on a register value is hidden in these contracts.
Reset capabilities supply an actual word and its uniform execution law.
The pop word depends only on the finite prefix length.
-/

namespace OpenTuring.Calculus.CGB2.BeforeAX
open OpenTuring.Calculus.CGB2

variable {E : AxiomPrefix Nat}

theorem tailOk_shift_step {cs : List (Command Nat)} {t x w d h : Nat} {out : (Memory Nat)}
    (ht : RunsToOrHalts nativeOperations E cs ⟨h, w, d, x⟩ out) :
    RunsToOrHalts nativeOperations E (.shift :: cs) ⟨t, Cantor.pair x w, d, h⟩ out := by
  by_cases h1 : t + h = 1
  · left; simp [runCommands, stepCommand, h1]
  · exact RunsToOrHalts.cons (by simp [stepCommand, shiftMemory, h1]) ht

/-- An executable reset capability: save the old top and clear all working
registers, uniformly over the existing stack. A concrete prefix must prove this
law for its chosen word. -/
structure Reset (E : AxiomPrefix Nat) where
  word : List (Command Nat)
  runs (t W d h : Nat) : RunsToOrHalts nativeOperations E word ⟨t, W, d, h⟩ ⟨0, Cantor.pair t W, 0, 0⟩

/-- The unextended calculus has a save-and-clear word without requiring
any suffix axioms. This is an explicit reset proof for the empty prefix. -/
def Reset.empty : Reset ⟨[]⟩ where
  word := [.ax 0 0 0, .shift, .shift, .shift, .shift, .shift, .mp 0]
  runs t W d h := by
    refine RunsToOrHalts.cons (y := ⟨if 0 ≠ d + 0 ∧ 0 ≠ h + 0 then cAxG 0 (d + 0) (h + 0) else 0,
      Cantor.pair (cAxA16 0 (d + 0) (h + 0))
        (Cantor.pair (cAxA5' 0 (d + 0) (h + 0))
          (Cantor.pair (cAxA2 (d + 0) (h + 0))
            (Cantor.pair (cAxA7 0 (d + 0) (h + 0) d)
              (Cantor.pair (cQ d h) (Cantor.pair t W))))), 0, 0⟩) rfl ?_
    refine tailOk_shift_step (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step
      (tailOk_shift_step ?_))))
    refine RunsToOrHalts.cons (y := ⟨0, Cantor.pair t W, 0, 0⟩) ?_ (RunsToOrHalts.nil _)
    have different (a b x y : Nat) : cQ a b ≠ cI x y := by unfold cQ cI; omega
    simp [stepCommand, different]

theorem tailOk_shifts (n : Nat) (m : (Memory Nat)) :
    RunsToOrHalts nativeOperations E (List.replicate n .shift) m ((shiftMemoryRep nativeOperations) n m) := by
  induction n generalizing m with
  | zero => exact RunsToOrHalts.nil _
  | succ n ih =>
    have next := tailOk_shift_step (t := m.t) (x := Cantor.unpairLeft m.w) (w := Cantor.unpairRight m.w)
      (d := m.d) (h := m.h) (ih ((shiftMemory nativeOperations) m))
    simpa only [Cantor.unpairLeft, Cantor.unpairRight, Cantor.pair_unpair,
      List.replicate_succ, shiftMemoryRep] using next

/-- Any finite prefix ending in two entries with a failed MP0 comparison
admits the same length-indexed save-and-clear construction. -/
def Reset.ofSuffix (initial : List Nat) (antecedent hypothesis : Nat)
    (entries : E.entries = initial ++ [antecedent, hypothesis])
    (noncollision : hypothesis ≠ cI antecedent 0) : Reset E where
  word := .ax 0 0 0 :: (List.replicate (E.entries.length + 5) .shift ++ [.mp 0])
  runs t W d h := by
    apply RunsToOrHalts.cons (stepCommand_ax nativeOperations E 0 0 0 _)
    let xs := [cAxA16 0 (d + 0) (h + 0), cAxA5' 0 (d + 0) (h + 0),
      cAxA2 (d + 0) (h + 0), cAxA7 0 (d + 0) (h + 0) d, cQ d h] ++ initial
    have shifted := tailOk_shifts (E := E) (xs.length + 2)
      ⟨if 0 ≠ d + 0 ∧ 0 ≠ h + 0 then cAxG 0 (d + 0) (h + 0) else 0,
        (xs ++ [antecedent, hypothesis]).foldr Cantor.pair (Cantor.pair t W), 0, 0⟩
    rw [shiftMemoryRep_prefix nativeOperations Cantor.unpairLeft_pair Cantor.unpairRight_pair] at shifted
    have cleared : RunsToOrHalts nativeOperations E [.mp 0] ⟨antecedent, Cantor.pair t W, 0, hypothesis⟩
        ⟨0, Cantor.pair t W, 0, 0⟩ :=
      RunsToOrHalts.cons (by simp [stepCommand, noncollision]) (RunsToOrHalts.nil _)
    simpa [xs, axOutput, entries, List.foldr_append, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc] using RunsToOrHalts.append shifted cleared

/-- Remove one stack cell while preserving the old top. The shift count is
computed from the finite prefix, including the empty prefix. -/
def popWord (E : AxiomPrefix Nat) : List (Command Nat) :=
  [.ax 0 0 0] ++ List.replicate (E.entries.length + 7) .shift

theorem popWord_ok (t x W d h : Nat) :
    RunsToOrHalts nativeOperations E (popWord E) ⟨t, Cantor.pair x W, d, h⟩ ⟨t, W, 0, x⟩ := by
  apply RunsToOrHalts.cons (stepCommand_ax nativeOperations E 0 0 0 _)
  let xs := [cAxA16 0 (d + 0) (h + 0), cAxA5' 0 (d + 0) (h + 0),
    cAxA2 (d + 0) (h + 0), cAxA7 0 (d + 0) (h + 0) d, cQ d h] ++ E.entries
  have shifted := tailOk_shifts (E := E) (xs.length + 2)
    ⟨if 0 ≠ d + 0 ∧ 0 ≠ h + 0 then cAxG 0 (d + 0) (h + 0) else 0,
      (xs ++ [t, x]).foldr Cantor.pair W, 0, 0⟩
  rw [shiftMemoryRep_prefix nativeOperations Cantor.unpairLeft_pair Cantor.unpairRight_pair] at shifted
  simpa [xs, axOutput, List.foldr_append, List.foldr_cons, List.foldr_nil,
    List.nil_append,
    List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using shifted

/-- A positive implication consequent rules out collision with MP0. -/
theorem implication_positive_noncollision {a b x : Nat} (positive : 0 < b) :
    cI a b ≠ cI x 0 := by
  intro equal
  have pairs : Cantor.pair b a = Cantor.pair 0 x := by unfold cI at equal; omega
  have heads := congrArg Cantor.unpairLeft pairs
  simp only [Cantor.unpairLeft_pair] at heads
  omega

end OpenTuring.Calculus.CGB2.BeforeAX
