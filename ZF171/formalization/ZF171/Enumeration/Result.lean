module
public import OpenTuring.Calculus.CGB2.BeforeAX.Completeness

public import ZF171.Verification.Canonical
public import ZF171.Enumeration.Simulation

@[expose] public section

namespace ZF171.Verification

open ZF171.VM.TreeData

open ZF171.Enumeration OpenTuring.Calculus.CGB2

/-- From the explicit all-blank Turing machine, through its register, command, and proof layers. -/
theorem halts_iff_cgb2 : ZF171.Halts ↔ CGB2Inconsistent := by
  have canon : canonicalState =
      (⟨(⟨21, by decide⟩ : Fin registerDAG.size).cast registerDAG_size,
        storeToRegs (initialState nativeOperations)⟩ : OpenTuring.RegisterMachine.State (Fin registerCount) (Fin registerProgramSize)) := by
    unfold canonicalState
    congr 1
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl
  rw [halts_iff_canonical, canon]
  exact (logicalHalts_iff_enumerator (initialState nativeOperations)).trans ((BeforeAX.enumeratorHalts_iff_inconsistent BeforeAX.Reset.empty).trans BeforeAX.Derives.empty_iff)

end ZF171.Verification
