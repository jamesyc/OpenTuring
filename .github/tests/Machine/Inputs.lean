module
import OpenTuring.Machine.Packed.Table
import OpenTuring.SetTheory.PackedHalting
import OpenTuring.Arithmetic.StandardRun

open OpenTuring.Machine OpenTuring.Machine.Binary

-- Numeric targets must fit before they become finite state labels.
example : (Action.checked true .right 1 : Action (Fin 2)).next.val = 1 := by
  fail_if_success have bad : Action (Fin 2) := Action.checked true .right 2
  rfl

private def labels : StateEncoding Bool where
  states := [true, false]
  covers := by intro b; cases b <;> decide
  code := fun b => if b then 17 else 4
  injective := by
    intro a b h
    cases a <;> cases b <;> simp_all

/--
error: Tactic `decide` proved that the proposition
  true ∈ [false]
is false
-/
#guard_msgs in
example : StateEncoding Bool :=
  ⟨[false], by intro b; cases b <;> decide, labels.code, labels.injective⟩

/-- Largest representable halt label, then the first overflowing label. -/
example : (Packed.Machine.ofTransitions .standard [(⟨511, false, false⟩, ⟨511, true, true⟩)]).map
    (fun m => m.row? 0 true) = .ok (some ⟨511, true, true⟩) := rfl
example : Packed.Machine.ofTransitions .standard [(⟨0, false, false⟩, ⟨512, false, true⟩)] =
    .error ⟨1, 512, 512⟩ := rfl

open OpenTuring.Machine.Packed OpenTuring.Arithmetic.Machine

/-- The same literal has a different first digit at each of these widths. -/
def standard : StandardMachine :=
  Machine.ofLiteral (format := .standard) (workingStates := 1) 2048

def tenBits : RowFormat := ⟨10⟩

def wider : Machine tenBits :=
  Machine.ofLiteral (format := tenBits) (workingStates := 1) 2048

example : standard.row? 0 false = some ⟨0, false, false⟩ := rfl
example : OpenTuring.PartialRun.advance (step wider) blank 1 = some ⟨512, 0, 0⟩ := rfl
example : OpenTuring.PartialRun.advance (step wider) blank 2 = none := rfl

-- At this width the very same literal enters terminal state 512.
example : (haltsDef wider).val.Evalb (![] : Fin 0 → Nat) :=
  (eval_blankHalting_iff_halts wider).mpr ⟨1, ⟨512, 0, 0⟩, rfl, rfl⟩

-- Two distinct terminal numerals survive in the symbolic encoding.
open OpenTuring.SetTheory.Standard

def wideMachine : Machine ⟨21⟩ :=
  Machine.ofLiteral ⟨21⟩ 1 ((4 * 1048576 + 1) + 2^23 * (4 * 1234567 + 3))

example : stateCodes wideMachine 0 = [0, 1048576, 1234567] := by decide +kernel

example : stateCodes wideMachine 9 = [9, 0, 1048576, 1234567] := by decide +kernel
