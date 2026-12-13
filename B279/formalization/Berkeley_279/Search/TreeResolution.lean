/- Adapted from ZF171 at OpenTuring commit ef71a41a8fa406b5a0379bd6edfa68f98d7cc468.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see LICENSE. -/
module
public import Berkeley_279.Search.TreeData
public import Berkeley_279.Machine.NormalizedProgram
public import Berkeley_279.Machine.DecoderCertified
@[expose] public section

namespace Berkeley_279.Search.TreeData

open OpenTuring.RegisterMachine

/-- Check syntactic instruction resolution on the normalized search tree. -/
def siteResolves (i : Nat) : Bool := (registerDAG.instruction? id i).isSome

set_option maxRecDepth 16384 in
/-- Reuse the checked native sites through structural normalization and register
renaming. No second per-site reduction is needed for the logical tree. -/
theorem normalized_sites_resolve : OpenTuring.Verification.Interval siteResolves 0 7332 := by
  intro i _ upper
  have checked := (Bool.and_eq_true_iff.mp
    (Native.Decoder.all_decoder_sites i (Nat.zero_le _) upper)).1
  change (Native.Decoder.graph.instruction? Native.Decoder.physicalRegister i).isSome = true at checked
  change (Native.Decoder.normalizedGraph.instruction? id i).isSome = true
  rw [Native.Decoder.normalized_instruction_eq]
  change (Native.Decoder.graph.instruction? id i).isSome = true
  unfold ProgramTree.instruction? at checked ⊢
  cases h : Native.Decoder.graph.nthSite i with
  | none => simp [h] at checked
  | some site =>
    simp only [h, Option.bind_some] at checked ⊢
    rw [ProgramTree.resolveSite_map] at checked
    simpa only [Option.isSome_map] using checked

theorem registerDAG_checked : registerDAG.resolutionError? (fun _ => true) = none := by
  apply (registerDAG.resolutionError?_eq_none_iff _).mpr
  refine ⟨registerDAG_wellFormed, fun pc _ => ?_⟩
  exact normalized_sites_resolve pc.val (Nat.zero_le _) pc.isLt

theorem registerDAG_instruction (mapReg : Fin registerCount → Fin registerCount)
    (pc : Fin registerDAG.size) :
    registerDAG.instruction? mapReg pc.val = some (registerDAG.programWithFallback mapReg (fun _ => .halt) pc) :=
  ProgramTree.instruction?_of_checked registerDAG_checked mapReg pc rfl (fun _ => .halt)

end Berkeley_279.Search.TreeData
