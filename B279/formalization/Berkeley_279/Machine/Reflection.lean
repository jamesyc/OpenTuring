module
public import Berkeley_279.Machine.Quotient
public import Berkeley_279.Machine.MirrorData
public import OpenTuring.Machine.Packed.Reflection
@[expose] public section

namespace Berkeley_279.Machine

open OpenTuring.Machine.Packed

def mirrorRowCheck (i : Nat) : Bool :=
  decide (MirroredRow (prequotientMachine.table.lookup i) (mirrorMachine.table.lookup i))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
verify_interval mirrorRowsChecked 0 564 32 using mirrorRowCheck

theorem mirror_rows (q : Fin 282) (b : Fin 2) :
    MirroredRow (prequotientMachine.table.lookup (2 * q.val + b.val))
      (mirrorMachine.table.lookup (2 * q.val + b.val)) := by
  have qr := q.isLt
  have br := b.isLt
  simpa only [mirrorRowCheck, decide_eq_true_eq] using
    mirrorRowsChecked (2 * q.val + b.val) (Nat.zero_le _) (by omega)

theorem mirror_working_states : mirrorMachine.workingStates = 282 := rfl

theorem mirror_correct : Mirrors prequotientMachine mirrorMachine :=
  ⟨rfl, mirror_rows⟩

theorem reflected_blank_halting_iff :
    OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step mirrorMachine) blank ↔ OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step machine) blank := by
  have blankEq : reflectConfiguration blank = blank := rfl
  simpa only [blankEq] using (mirror_correct.halts_iff blank).symm.trans blank_quotient_halting_iff

end Berkeley_279.Machine
