module
import OpenTuring.Logic.FormulaSize
import OpenTuring.Logic.GroupedBinaryStep
meta import OpenTuring.Logic.FormulaSize
meta import OpenTuring.Logic.GroupedBinaryStep

open OpenTuring.Logic.Membership

open OpenTuring.Logic.Membership OpenTuring.Logic.Membership.UncheckedSetFormula OpenTuring.Machine.Binary

-- Intern a constructor after its children. Equal subformulas receive the same ID.
private abbrev Key := Nat × Nat × Nat
private abbrev Index := Std.HashMap Key Nat

private def intern (key : Key) : StateM Index Nat := do
  let seen ← get
  if let some i := seen[key]? then return i
  set (seen.insert key seen.size)
  return seen.size

-- Preorder wire format: one opcode byte and unsigned LEB128 for each variable
-- index. Child formulas follow directly, so there are no lengths or offsets.
private def indexBytes (n : Nat) := n.log2 / 7 + 1

private def formulaStats : Formula → StateM Index (Nat × Nat)
  | .bot => return (← intern (0, 0, 0), 1)
  | .mem x y => return (← intern (1, x, y), 1 + indexBytes x + indexBytes y)
  | .eq x y => return (← intern (2, x, y), 1 + indexBytes x + indexBytes y)
  | .and p q => binary 3 (formulaStats p) (formulaStats q)
  | .or p q => binary 4 (formulaStats p) (formulaStats q)
  | .imp p q => binary 5 (formulaStats p) (formulaStats q)
  | .all p => unary 6 (formulaStats p)
  | .ex p => unary 7 (formulaStats p)
where
  unary (tag : Nat) (child : StateM Index (Nat × Nat)) := do
    let (i, bytes) ← child
    return (← intern (tag, i, 0), bytes + 1)
  binary (tag : Nat) (a b : StateM Index (Nat × Nat)) := do
    let (i, left) ← a
    let (j, right) ← b
    return (← intern (tag, i, j), 1 + left + right)

-- Dense states, two live rows per state, right-moving self-loops.
def sample (n : Nat) (grouped : Bool) : Formula :=
  let states := List.finRange n
  let table : Transition (Fin n) := fun q read => some ⟨read, .right, q⟩
  let build := if grouped then groupedBinaryStep else binaryStep
  build states Fin.val table ⟨0, 1, 2⟩ ⟨3, 4, 5⟩ 6

public def main (args : List String) : IO Unit := do
  let [mode, count] := args | throw <| IO.userError "expected rows|grouped and a state count"
  unless mode == "rows" || mode == "grouped" do throw <| IO.userError "unknown mode"
  let some n := count.toNat? | throw <| IO.userError "expected a natural state count"
  let formula := sample n (mode == "grouped")
  let ((_, bytes), distinct) := (formulaStats formula).run {}
  IO.println s!"{mode} {n} states: {formula.nodes} expanded nodes, {distinct.size} distinct nodes, {bytes} bytes"
