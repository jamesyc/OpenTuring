module

import OpenTuring.Machine.Packed.BinaryTable
import ZF171.Machine

open OpenTuring.Machine Packed

private abbrev table : Binary.Transition (Fin 171) := ZF171.Transition.toBinary ZF171.table

private theorem validBefore120 {working : Nat} (p : Fin 171) (read : Bool)
    (before : p.val < 120) (active : p.val < working) :
    BinaryTable.cellError .standard working table p read = none := by
  cases entry : ZF171.table p read with
  | none =>
    have equal := (ZF171.halt_iff_control p read).mp entry
    exact False.elim (Nat.ne_of_lt before (congrArg Fin.val equal.1))
  | some action =>
    have fits : action.next.val < RowFormat.standard.capacity :=
      Nat.lt_trans action.next.isLt (by decide)
    simp [BinaryTable.cellError, table, ZF171.Transition.toBinary, entry, active, fits]

/-- The literal table has a missing active row at state 120 on false. -/
example : Machine.ofBinaryTable .standard 171 table = .error (.missingActiveRow 120 false) := by
  apply Machine.ofBinaryTable_error_at (q := 120) (read := false) (by decide) (by rfl)
  intro p bit before
  have state : p.val < 120 := by
    change 2 * p.val + bit.toNat < 240 at before
    omega
  exact validBefore120 p bit state p.isLt

/-- Moving the boundary to 120 rejects its true entry as a terminal action. -/
example : Machine.ofBinaryTable .standard 120 table = .error (.actionInTerminalState 120 true) := by
  apply Machine.ofBinaryTable_error_at (q := 120) (read := true) (by decide) (by rfl)
  intro p bit before
  change 2 * p.val + bit.toNat < 241 at before
  by_cases active : p.val < 120
  · exact validBefore120 p bit active active
  · have state : p = 120 := Fin.ext (by change p.val = 120; omega)
    subst p
    cases bit
    · rfl
    · exact (Nat.lt_irrefl 241 before).elim
