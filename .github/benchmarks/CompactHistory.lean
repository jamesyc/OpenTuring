module
import OpenTuring.Logic.FormulaSize
import OpenTuring.Logic.BinaryHaltingFormula.Syntax
meta import OpenTuring.Logic.FormulaSize
meta import OpenTuring.Logic.BinaryHaltingFormula.Syntax

open OpenTuring.Logic.Membership OpenTuring.Machine.Binary

-- One state, one successful self-loop and one missing row. A nonzero
-- label occurs in the start, the source, the destination and the stop.
private def labels (n : Nat) : StateEncoding Unit :=
  ⟨[()], by intro q; cases q; decide, fun _ => n, by intro a b _; cases a; cases b; rfl⟩

private def table : Transition Unit
  | (), false => some ⟨true, .right, ()⟩
  | (), true => none

private def sample (unary : Bool) (n : Nat) : Sentence :=
  if unary then binaryHaltingSentenceUnary (labels n) table ()
  else binaryHaltingSentence (labels n) table ()

public def main (args : List String) : IO Unit := do
  let [mode, width] := args | throw <| IO.userError "expected unary|compact and a bit width"
  unless mode == "unary" || mode == "compact" do throw <| IO.userError "unknown mode"
  let unary := mode == "unary"
  let some k := width.toNat? | throw <| IO.userError "expected a natural bit width"
  unless 1 ≤ k && k ≤ (if unary then 10 else 64) do
    throw <| IO.userError "use 1–10 bits for unary or 1–64 for compact"
  let n := 2^k - 1
  let t₀ ← IO.monoNanosNow
  let sentence := sample unary n
  let t₁ ← IO.monoNanosNow
  let actual := sentence.formula.nodes
  let t₂ ← IO.monoNanosNow
  let numeral := if unary then 14 * n + 4 else 18 + 25 * (k - 1)
  let expected := 7772 + 4 * numeral
  unless actual == expected do throw <| IO.userError s!"expected {expected} nodes, got {actual}"
  IO.println s!"{mode} {k} bits: {actual} nodes, build {t₁ - t₀} ns, count {t₂ - t₁} ns"
