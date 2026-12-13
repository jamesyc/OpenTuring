module
import OpenTuring.Theory.ZF.ORear.Equiconsistency

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.ORear.Internal.Refutation OpenTuring.Theory.ZF.ORear.StandardSoundness

example : OpenTuring.Calculus.CGB2.CGB2Inconsistent ↔ OpenTuring.Calculus.ORear.ZFInconsistent :=
  OpenTuring.Theory.ZF.ORear.nativeInconsistent_iff_zfInconsistent
