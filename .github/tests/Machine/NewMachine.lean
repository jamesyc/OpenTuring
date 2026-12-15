module
import OpenTuring.Machine.Packed.Table
import OpenTuring.SetTheory.BinaryHalting
import OpenTuring.SetTheory.PackedHalting

open OpenTuring.Logic.Membership

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.Axioms OpenTuring.Theory.I3.NamedModels

open OpenTuring.Logic.FirstOrder
open OpenTuring.SetTheory.Standard
open OpenTuring.Machine.Binary

-- Start at state 1, write a mark, move right, and return to read that mark.
-- State 0 has an action on false and halts only on true.
private def twoState : Transition (Fin 2) := fun q b =>
  if q = 1 then some (Action.checked true .right 0) else
  if b then none else some (Action.checked false .left 0)

-- Check a transcribed start number before constructing the label, too.
private def start : Fin 2 := ⟨1, by decide⟩

example (v : Nat → ZFSet.{0}) : eval memSet (binaryHaltingSentence (.fin 2) twoState start).formula v := by
  exact (eval_binaryHaltingSentence_iff_execute (.fin 2) twoState start v).mpr ⟨3, rfl⟩

-- For packed input, supply the target width, working state count, and row bits.
open OpenTuring.Machine.Packed

private def packed : Machine ⟨10⟩ := (Machine.ofCanonicalLiteral ⟨10⟩ 1 2049 (by decide)).val

example (v : Nat → ZFSet.{0}) :
    eval memSet (packedHaltingSentence packed).formula v ↔
      ∃ n, OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step packed) blank n = none :=
  eval_packedBlankHaltingCompact_iff_run packed v

-- The compatibility route still projects to the original packed formula.
example {f : RowFormat} (m : Machine f) (q : Nat) :
    (packedHaltingSentenceUnary m q).formula = UncheckedSetFormula.packedHalting m q := rfl
