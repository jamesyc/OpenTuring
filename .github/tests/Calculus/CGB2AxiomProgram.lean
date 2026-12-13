module
import OpenTuring.Calculus.CGB2.AxiomProgram.Nat

set_option warningAsError true in
assert_not_imported Mathlib.Logic.Equiv.Defs Mathlib.Data.List.Basic

open OpenTuring.Calculus.CGB2.AxiomProgram

private def initial : AxState Nat := ⟨0, 5, [], 0, 0, 0, 0, 0, 0, 0⟩

example : execute natAxOps [.inc1] initial = some (.norm, { initial with t := 6 }) := rfl

-- The gate is terminal even when the tail would otherwise succeed.
example : execute natAxOps [.gate, .inc1] initial = none := rfl

example (word : List AxAtom) (s : AxState Nat) :
    execute natAxOps ([.inc1] ++ word) s =
      (execute natAxOps [.inc1] s).bind (fun result => execute natAxOps word result.2) :=
  execute_append natAxOps _ _ rfl s

-- The symbolic interpreter is polymorphic in the value universe.
universe u
example {Value : Type u} [DecidableEq Value] (ops : AxOps Value) (s : AxState Value) :
    stepNormal ops s .inc1 = some { s with t := ops.inc s.t } := rfl
