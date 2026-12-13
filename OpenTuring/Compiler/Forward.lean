module
public import OpenTuring.Compiler.Paths
public import OpenTuring.Machine.Reach
public import OpenTuring.Machine.Simulation

open OpenTuring.Machine.Simulation (Terminates)
@[expose] public section

namespace OpenTuring.Compiler

variable {V : Type v} {Reg : Type u} [DecidableEq Reg]
variable [OfNat V 0] [OfNat V 1] [Add V] [Sub V] [DecidableEq V]

open OpenTuring.Compiler.ControlWords (stripThrough)

private theorem normal_ne_halt : Flow.normal ≠ .halt := by decide
private theorem escape_ne_halt (n : Nat) : Flow.escape n ≠ .halt := by intro h; cases h
private theorem repeatAt_ne_halt (n : Nat) : Flow.repeatAt n ≠ .halt := by intro h; cases h

def LeavesAt (root : (Program Reg)) (start : (PathState V Reg)) (boundary : List Bool) (flow : Flow) (final : (Store V Reg)) : Prop :=
  if flow = .halt then OpenTuring.PartialRun.HaltsWith (step root) start (fun terminal => terminal.registers = final)
  else OpenTuring.PartialRun.Positive (step root) start (atPath (destination boundary flow) final)

theorem LeavesAt.prepend {root : (Program Reg)} {start next : (PathState V Reg)} {boundary : List Bool}
    {flow : Flow} {final : (Store V Reg)} (first : OpenTuring.PartialRun.Positive (step root) start next)
    (rest : LeavesAt root next boundary flow final) : LeavesAt root start boundary flow final := by
  cases flow <;> simp only [LeavesAt, normal_ne_halt, escape_ne_halt, repeatAt_ne_halt,
    ↓reduceIte] at rest ⊢
  · exact first.trans rest
  · exact first.trans rest
  · exact first.trans rest
  · obtain ⟨n, _, run⟩ := OpenTuring.PartialRun.Positive.iff_advance.mp first
    exact rest.prepend run

private theorem leave_left {root : (Program Reg)} {start : (PathState V Reg)} {flow out : Flow} {t : (Store V Reg)}
    (p : List Bool) (hOut : flow.fromLeft = some out)
    (h : LeavesAt root start (p ++ [false]) flow t) : LeavesAt root start p out t := by
  cases flow with
  | normal => simp [Flow.fromLeft] at hOut
  | halt => cases hOut; exact h
  | repeatAt k =>
    cases hOut
    simpa only [LeavesAt, repeatAt_ne_halt, ↓reduceIte, destination, List.reverse_append,
      List.reverse_singleton, List.reverse_nil, List.nil_append, List.singleton_append, stripMany_miss (by decide : false ≠ true)]
      using h
  | escape k =>
    cases k with
    | zero =>
      cases hOut
      simpa only [LeavesAt, escape_ne_halt, normal_ne_halt, ↓reduceIte, destination,
        List.reverse_append, List.reverse_singleton, List.reverse_nil, List.nil_append, List.singleton_append, stripMany_hit, stripMany, stripThrough, ↓reduceIte,
        incrementPath] using h
    | succ n =>
      cases hOut
      simpa only [LeavesAt, escape_ne_halt, ↓reduceIte, destination, List.reverse_append,
        List.reverse_singleton, List.reverse_nil, List.nil_append, List.singleton_append, stripMany_hit] using h

private theorem leave_right {root : (Program Reg)} {start : (PathState V Reg)} {flow out : Flow} {t : (Store V Reg)}
    (p : List Bool) (hOut : flow.fromRight = some out)
    (h : LeavesAt root start (p ++ [true]) flow t) : LeavesAt root start p out t := by
  cases flow with
  | normal =>
    cases hOut
    simpa only [LeavesAt, normal_ne_halt, ↓reduceIte, destination, increment_right, atPath,
      trimPC_append_zero] using h
  | halt => cases hOut; exact h
  | repeatAt k =>
    cases k with
    | zero => simp [Flow.fromRight] at hOut
    | succ k =>
      cases hOut
      simpa only [LeavesAt, repeatAt_ne_halt, ↓reduceIte, destination, List.reverse_append,
        List.reverse_singleton, List.reverse_nil, List.nil_append, List.singleton_append, stripMany_hit] using h
  | escape k =>
    cases hOut
    simpa only [LeavesAt, escape_ne_halt, ↓reduceIte, destination, List.reverse_append,
      List.reverse_singleton, List.reverse_nil, List.nil_append, List.singleton_append, stripMany_miss (by decide : true ≠ false)]
      using h

private theorem left_normal {root : (Program Reg)} {p : List Bool} {s t : (Store V Reg)}
    (h : LeavesAt root (atPath (p ++ [false]) s) (p ++ [false]) .normal t) :
    OpenTuring.PartialRun.Positive (step root) (atPath p s) (atPath (p ++ [true]) t) := by
  simpa only [LeavesAt, normal_ne_halt, ↓reduceIte, destination, increment_left, atPath,
    trimPC_append_zero] using h

private theorem return_to_sequence {root : (Program Reg)} {p : List Bool} {s t : (Store V Reg)}
    (h : LeavesAt root (atPath (p ++ [true]) s) (p ++ [true]) (.repeatAt 0) t) :
    OpenTuring.PartialRun.Positive (step root) (atPath (p ++ [true]) s) (atPath p t) := by
  simpa only [LeavesAt, repeatAt_ne_halt, ↓reduceIte, destination, List.reverse_append,
    List.reverse_singleton, List.reverse_nil, List.nil_append, List.singleton_append, stripMany_hit, stripMany, stripThrough, ↓reduceIte, List.reverse_reverse] using h

/-- A structured execution is realized by the literal path operations.
Normal continuations take at least one register-program step. -/
theorem Executes.realizes {root subtree : (Program Reg)} {s t : (Store V Reg)} {out : Flow}
    (structured : Executes subtree s out t) (p : List Bool) (located : locate root p = some subtree) :
    LeavesAt root (atPath p s) p out t := by
  induction structured generalizing p with
  | instruction op s =>
    have h := step_at_op located s
    cases effect : op.effect s with
    | mk out final =>
      rw [effect] at h
      by_cases stopped : out = .halt
      · simp only [stopped, LeavesAt, ↓reduceIte] at h ⊢
        have finalStore : final = s := by
          have unchanged := op.halt_preserves s (by rw [effect]; exact stopped)
          simpa only [effect] using unchanged
        exact ⟨0, atPath p s, rfl, h, finalStore.symm⟩
      · simp only [stopped, LeavesAt, ↓reduceIte] at h ⊢
        exact ⟨_, h, .refl⟩
  | leftExit execution previous ih =>
    have h := leave_left p previous (ih (p ++ [false]) (locate_left located))
    simpa only [atPath, trimPC_append_zero] using h
  | rightExit execLeft execRight previous ihL ihR =>
    have left := left_normal (ihL (p ++ [false]) (locate_left located))
    have right := leave_right p previous (ihR (p ++ [true]) (locate_right located))
    exact right.prepend left
  | reenter execLeft execRight execAgain ihL ihR ihRest =>
    have left := left_normal (ihL (p ++ [false]) (locate_left located))
    have right := return_to_sequence (ihR (p ++ [true]) (locate_right located))
    exact (ihRest p located).prepend (left.trans right)

end OpenTuring.Compiler
