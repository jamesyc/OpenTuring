module
public meta import Lean.Elab.Command
public meta import I0_387.Comparison.Mapping

/-! Build a compact map from source sites to physical representatives. The
separate kernel proof checks every observable edge and its raw physical target. -/
open Lean Elab Command
namespace I0_387.Comparison
open OpenTuring.RegisterMachine.Observable
private meta abbrev Index := Std.HashMap Nat Nat
private meta abbrev Row := Nat × Nat × List Nat

/-- Only source labels are traversed. Computing the mapped representative
does not inspect the source's outgoing edges in the physical controller. -/
private meta partial def explore (rs : Array (Option Routes)) (es : Array Nat)
    (work : List Nat) (seen : Index) (rows : Array Row) : CommandElabM (Index × Array Row) := do
  let pc :: rest := work | return (seen, rows)
  if seen.contains pc then return ← explore rs es rest seen rows
  let some representative := mappedWith (fun i => rs[i]?.join) es pc
    | throwError "source address {pc} has no physical mapping"
  let some op := SourceControl.sourceStep pc | throwError "undefined source address {pc}"
  let next := match op with
    | .halt => []
    | .inc _ p => [p]
    | .dec _ z p => [z,p]
  explore rs es (next ++ rest) (seen.insert pc rows.size) (rows.push (pc,representative,next))

private meta def packed (seen : Index) (row : Row) : CommandElabM Nat := do
  let (a,b,children) := row
  unless a < 2^52 && b < 2^46 do throwError "address out of range"
  let edge (i : Nat) := (children[i]?.bind (fun x => seen[x]?)).getD 0
  return a + (b <<< 52) + (edge 0 <<< 98) + (edge 1 <<< 112)

private meta def chunkId (i : Nat) := mkIdent (.mkSimple s!"c{i}")

private meta partial def chooseChunk (i : Ident) (lo hi : Nat) : CommandElabM (TSyntax `term) := do
  if hi == lo+1 then return ⟨(chunkId lo).raw⟩
  let mid := (lo+hi)/2
  let left ← chooseChunk i lo mid
  let right ← chooseChunk i mid hi
  `(if $i < $(quote mid) then $left else $right)

elab "discover_relation" : command => do
  let some es := entries | throwError "could not map the operator entries"
  unless es.back? == mapped es 16 do throwError "mapped operator return disagrees with dispatcher"
  let rs := (Array.range 511).map routes
  let (seen, rows) ← explore rs es [1] {} #[]
  unless rows.size == 15103 do throwError "unexpected relation size"
  let data ← rows.mapM (packed seen)
  for c in [:256] do
    let mut bits := 0
    for j in [:64] do
      bits := bits + (data.getD (c*64+j) data[0]! <<< (126*j))
    let name := chunkId c
    elabCommand (← `(@[expose] public def $name : Nat := $(quote bits)))
  let i := mkIdent `i
  let name := mkIdent `chunk
  elabCommand (← `(@[expose] public def $name ($i : Nat) : Nat := $(← chooseChunk i 0 256)))
  let index := mkIdent `entryIndex
  elabCommand (← `(@[expose] public def $index : Nat := $(quote (seen[77]!))))

end I0_387.Comparison
