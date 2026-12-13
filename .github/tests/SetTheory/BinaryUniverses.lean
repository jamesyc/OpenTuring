module
import Turing.SetTheory.BinaryHalting
import Turing.SetTheory.BinaryPadding

open Turing.Machine.Binary
open Turing.Logic.Membership
open Turing.Logic.Membership.UncheckedSetFormula (binaryHalting)
open Turing.SetTheory.Standard

universe u

-- The finite enumeration constrains cardinality, not the carrier's Lean universe.
example {Q : Type u} (labels : StateEncoding Q) (table : Transition Q) (start : Q)
    (valuation : Nat → ZFSet.{0}) :
    eval memSet (binaryHalting labels table start) valuation ↔
      ∃ n, Turing.PartialRun.advance (step table) (Zipper.blank start).project n = none :=
  eval_binaryHalting_iff_execute labels table start valuation

example {Q : Type u} (table : Transition Q) (z : Zipper Q) (n : Nat) :
    (Turing.PartialRun.advance (Zipper.step table) z n).map Zipper.project =
      Turing.PartialRun.advance (step table) z.project n := Zipper.advance_project table z n

open Turing.SetTheory.Arithmetic Turing.Machine.Binary.Terminal
open Turing.Logic.Membership.UncheckedSetFormula (finBinaryHalting)

example (M : TM 2) : (M.pad (by decide : 2 ≤ 3)).Halts ↔ M.Halts :=
  M.halts_pad_iff _

example {V : Type u} (M : TM 2) (E : V → V → Prop) (s : Nat → V)
    (h : eval E (finBinaryHalting M.partialTable 0) s) :
    eval E (finBinaryHalting (M.pad (by decide : 2 ≤ 3)).partialTable 0) s :=
  eval_finBinaryHalting_pad M _ E s h
