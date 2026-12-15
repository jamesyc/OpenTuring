module
public import Berkeley_279.Machine.Quotient
public import Berkeley_279.Machine.MirrorData
public import OpenTuring.Machine.Packed.Reflection
@[expose] public section

namespace Berkeley_279.Machine

open OpenTuring.Machine.Packed

set_option maxRecDepth 16384 in
theorem mirror_correct : Mirrors prequotientMachine mirrorMachine :=
  Mirrors.of_directionMask rfl (by decide +kernel)

theorem mirror_rows (q : Fin 282) (b : Fin 2) :
    MirroredRow (prequotientMachine.table.lookup (2 * q.val + b.val))
      (mirrorMachine.table.lookup (2 * q.val + b.val)) :=
  mirror_correct.rows q b

theorem mirror_working_states : mirrorMachine.workingStates = 282 := rfl

theorem reflected_blank_halting_iff :
    OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step mirrorMachine) blank ↔ OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step machine) blank := by
  have blankEq : reflectConfiguration blank = blank := rfl
  simpa only [blankEq] using (mirror_correct.halts_iff blank).symm.trans blank_quotient_halting_iff

end Berkeley_279.Machine
