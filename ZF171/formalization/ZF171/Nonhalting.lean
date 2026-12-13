module

public import ZF171.StatementORear
public import ZF171.Interpretation.StandardSoundness
public import OpenTuring.Theory.ZF.ORear.Equiconsistency

@[expose] public section
namespace ZF171

/-- A blank-tape halting computation exists exactly when O'Rear's specified
Hilbert calculus derives the code of self-membership. -/
theorem halts_iff_refutation : Halts ↔ ConjectureMachines.ZFInconsistent :=
  Verification.halts_iff_cgb2.trans
    (OpenTuring.Theory.ZF.ORear.nativeInconsistent_iff_zfInconsistent.trans orear_iff)

/-- The standard cumulative hierarchy validates the refutation search. -/
theorem nonhalting : ¬ Halts := StandardCGB2.direct_nonhalting

end ZF171
