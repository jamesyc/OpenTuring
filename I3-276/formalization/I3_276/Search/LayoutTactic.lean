module
public meta import Lean.Elab.Tactic
public meta import I3_276.Search.Placement
public meta import I3_276.Search.SourceCode
public import I3_276.Search.Placement
public import I3_276.Search.SourceCode

namespace I3_276.Search
open Lean Meta Elab Tactic

private meta def labelExpr : Label → Expr
  | .entry => mkConst ``Label.entry
  | .context => mkConst ``Label.context
  | .rows => mkConst ``Label.rows

private meta def listExpr (xs : List Expr) : Expr :=
  let ty := mkConst ``Stmt
  xs.foldr (mkApp2 (mkApp (mkConst ``List.cons [0]) ty)) (mkApp (mkConst ``List.nil [0]) ty)

private meta partial def literal : Stmt → Expr
  | .inc r => mkApp (mkConst ``Stmt.inc) (toExpr r)
  | .go l => mkApp (mkConst ``Stmt.go) (labelExpr l)
  | .halt => mkConst ``Stmt.halt
  | .branch r p q => mkApp3 (mkConst ``Stmt.branch) (toExpr r) (literal p) (literal q)
  | .loop r b p => mkApp3 (mkConst ``Stmt.loop) (toExpr r) (toExpr b) (literal p)
  | .seq ps => mkApp (mkConst ``Stmt.seq) (listExpr (ps.map literal))

private meta partial def weight : Stmt → Nat
  | .seq ps => 1 + (ps.map weight).sum
  | .branch _ p q => 1 + weight p + weight q
  | .loop _ _ p => 1 + weight p
  | _ => 1

private meta def result (p : Stmt) (i k : Nat) : MetaM Nat :=
  match walk sourceCode 512 p i with
  | some .jump => pure k
  | some (.fall j) => pure j
  | none => throwError "layout mismatch from slot {i}"

/-- The statement expression and its proof share their subexpressions.
At each cut the kernel checks a closed equality and releases its
reduction cache before continuing with the next piece. -/
private meta partial def assemble (p : Stmt) (i k : Nat) : MetaM (Expr × Expr) := do
  let c := mkConst ``sourceCode
  let ie := toExpr i
  let ke := toExpr k
  let chunk := do
    let pe := literal p
    let ty := mkApp4 (mkConst ``Layout) c pe ie ke
    let proof := mkAppN (mkConst ``fits_sound) #[c,pe,ie,ke,← mkEqRefl (toExpr true)]
    return (pe, ← mkAuxTheorem ty proof)
  if weight p ≤ 96 then chunk else
    match p with
    | .seq (q::qs) =>
      let j ← if qs.isEmpty then pure k else result q i k
      let (head, headProof) ← assemble q i j
      let (tail, tailProof) ← assemble (.seq qs) j k
      let ps := tail.appArg!
      let cons := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Stmt) head ps
      let stmt := mkApp (mkConst ``Stmt.seq) cons
      return (stmt, mkAppN (mkConst ``Layout.cons) #[c,head,ie,toExpr j,ps,ke,headProof,tailProof])
    | .branch r s t =>
      let some (.decNZ _ zero positive) := sourceCode.row i | throwError "expected a counter test at slot {i}"
      let (yes, yesProof) ← assemble s positive k
      let (no, noProof) ← assemble t zero k
      let op ← mkAppM ``OpenTuring.RegisterMachine.Instruction.decNZ #[toExpr r, toExpr zero, toExpr positive]
      let hit ← mkEqRefl (← mkAppM ``some #[op])
      let valid ← mkDecideProof (← mkLt (toExpr r) (toExpr 12))
      let stmt := mkApp3 (mkConst ``Stmt.branch) (toExpr r) yes no
      return (stmt, mkAppN (mkConst ``Layout.branch) #[c,toExpr r,ie,toExpr zero,toExpr positive,yes,
        ke,no,valid,hit,yesProof,noProof])
    | _ => chunk

/-- Elaborate the closed layout proof from the structured program and its
physical entry, computing the intermediate addresses during elaboration. -/
elab "place_program " name:ident : tactic => do
  let l ← match name.getId with
    | `entry => pure Label.entry | `context => pure Label.context | `rows => pure Label.rows
    | _ => throwError "expected a scheduler label"
  liftMetaTactic fun goal => do
    let (_,proof) ← assemble (program l) (labelPC l) sourceCode.size
    goal.assign proof
    pure []

end I3_276.Search
