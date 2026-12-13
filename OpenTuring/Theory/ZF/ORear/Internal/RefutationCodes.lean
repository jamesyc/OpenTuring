module
public import OpenTuring.Theory.ZF.ORear.Internal.StagesAndHull
public import OpenTuring.Theory.ZF.ORear.Internal.ZFToCGB2

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Arithmetic.Model

variable {M : Type} [PAStructure M] [PAModel M]

/-- The proof checker designates code one. The logical rules use two
for falsity. Going from one to two uses the ZF interpretation of CGB2
and the compiler back to CGB2, not a numerical identification. -/
theorem inconsistent_iff_proves_falsum :
    CInconsistentA (PAM M) ↔ CProofA (PAM M) (cFA (PAM M)) := by
  constructor
  · intro h
    have proof := ndProvA_cgb2_to_cProofA
      (mzfInconsistent_to_ndProvA_cgb2 (cInconsistentA_to_mzfInconsistent h))
    rw [ctxCGB2ImpA_zero, toCGB2A_bot] at proof
    exact proof
  · exact cProof_mp (cProof_cExFalso (ofNatA (PAM M) 1))

end OpenTuring.Theory.ZF.ORear.Internal
