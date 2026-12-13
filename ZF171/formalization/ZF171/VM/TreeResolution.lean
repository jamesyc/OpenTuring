module

public import ZF171.VM.TreeData
public import OpenTuring.RegisterMachine.Tree.Navigation
public import OpenTuring.RegisterMachine.Tree.Checked
import OpenTuring.Verification.VerifyInterval

/-! Kernel-checked navigation and instruction resolution of the concrete register tree. -/

namespace ZF171.VM.TreeData

private def resolves (i : Nat) := (registerDAG.instruction? id i).isSome

verify_interval resolvedSites 0 2626 32 using resolves

public section

theorem registerDAG_depths : registerDAG.requiredDepths = (0, 0) := by decide +kernel

theorem registerDAG_checked : registerDAG.resolutionError? = none :=
  (registerDAG.resolutionError?_eq_none_iff _).mpr ⟨registerDAG_wellFormed,
    fun pc _ => resolvedSites pc.val (Nat.zero_le _) (by simpa only [registerDAG_size] using pc.isLt)⟩

theorem registerDAG_instruction (mapReg : Fin registerCount → Fin registerCount)
    (pc : Fin registerDAG.size) :
    registerDAG.instruction? mapReg pc.val = some (registerDAG.programWithFallback mapReg (fun _ => .halt) pc) :=
  OpenTuring.RegisterMachine.ProgramTree.instruction?_of_checked
    registerDAG_checked mapReg pc rfl (fun _ => .halt)

end

end ZF171.VM.TreeData
