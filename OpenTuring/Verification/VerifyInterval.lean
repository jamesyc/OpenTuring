module
public import OpenTuring.Verification.Interval
public meta import Lean.Elab.Command

namespace OpenTuring.Verification

open Lean in
/-- Join adjacent interval proofs in the order supplied. -/
macro "join_intervals" "[" proofs:term,+ "]" : term => do
  let first :: rest := proofs.getElems.toList | Macro.throwError "expected interval proofs"
  rest.foldlM (fun left right => `(Interval.join $left $right)) first

open Lean Elab Command in
/-- Prove an interval by splitting it into bounded kernel reductions. -/
elab "verify_interval " name:ident low:num high:num chunk:num " using " predicate:term : command => do
  let bound + 1 := chunk.getNat | throwErrorAt chunk "expected a positive chunk bound"
  if high.getNat < low.getNat then throwErrorAt high "upper endpoint is below the lower endpoint"
  let rec proveRange (lo hi : Nat) : CommandElabM Term := do
    let l := Syntax.mkNumLit (toString lo)
    let count := hi - lo
    if count ≤ bound + 1 then
      let n := Syntax.mkNumLit (toString count)
      `(checkRange_sound (p := $predicate) (low := $l) (count := $n) (by decide +kernel))
    else
      let mid := (lo + hi) / 2
      let leftProof ← proveRange lo mid
      let rightProof ← proveRange mid hi
      let savePart (a b : Nat) (proof : Term) : CommandElabM Ident := do
        let id ← withFreshMacroScope `(ident| intervalPart)
        let first := Syntax.mkNumLit (toString a)
        let last := Syntax.mkNumLit (toString b)
        elabCommand (← `(private theorem $id : Interval $predicate $first $last := $proof))
        return id
      let left ← savePart lo mid leftProof
      let right ← savePart mid hi rightProof
      `(Interval.join $left $right)
  termination_by hi - lo
  decreasing_by all_goals omega
  let proof ← proveRange low.getNat high.getNat
  elabCommand (← `(theorem $name : Interval $predicate $low $high := $proof))

end OpenTuring.Verification
