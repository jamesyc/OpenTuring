module
public import Lean

/-! Test support only. Do not import OpenTuring: each fixture tests its own public surface. -/
open Lean
namespace OTAxiomCheck

public meta inductive Policy where
  | exact    -- every declaration uses precisely the expected set
  | subset   -- no declaration uses an axiom outside the set
  | unionEq  -- the union across all declarations is precisely the set

public meta def standard : List Name := [`propext, `Classical.choice, `Quot.sound]

public meta def check (policy : Policy) (expected declarations : List Name) :
    Elab.Command.CommandElabM Unit := do
  if declarations.isEmpty then throwError "Empty axiom audit"
  let mut used := #[]
  for decl in declarations do
    unless (← getEnv).contains decl do throwError "Missing audited declaration {decl}"
    let actual ← collectAxioms decl
    unless actual.all expected.contains do
      throwError "Unexpected axioms for {decl}: permitted {expected}, got {actual}"
    match policy with
    | .exact =>
      unless expected.all actual.contains do
        throwError "Wrong axioms for {decl}: expected {expected}, got {actual}"
    | .subset => pure ()
    | .unionEq => used := used ++ actual
  if let .unionEq := policy then
    unless expected.all used.contains do
      throwError "Wrong aggregate axioms: expected {expected}, got {used}"

end OTAxiomCheck
