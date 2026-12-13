module
public import OpenTuring.Machine.PartialRun
@[expose] public section

universe u v

namespace OpenTuring.Machine

/-- A routine takes its entry configuration to its exit in the specified time,
for every choice of input parameters. A parameter can carry the tape outside a
local window, so preservation of the ambient tape is part of the contract. -/
def Fragment {C : Type u} {P : Type v} (step : C → Option C) (entry exit : P → C) (cost : P → Nat) : Prop :=
  ∀ p, PartialRun.advance step (entry p) (cost p) = some (exit p)

/-- Compose routines at their common boundary, retaining the exact cost. -/
theorem Fragment.seq {C : Type u} {P : Type v} {step : C → Option C} {entry middle exit : P → C}
    {firstCost secondCost : P → Nat} (first : Fragment step entry middle firstCost)
    (second : Fragment step middle exit secondCost) :
    Fragment step entry exit (fun p => firstCost p + secondCost p) :=
  fun p => PartialRun.advance_join (first p) (second p)

end OpenTuring.Machine
