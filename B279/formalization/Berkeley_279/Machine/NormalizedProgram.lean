module
public import Berkeley_279.Machine.NormalizedGraph
public import Berkeley_279.Machine.GraphProgram
@[expose] public section

namespace Berkeley_279.Native.Decoder

open OpenTuring.RegisterMachine

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
/-- This finite structural check validates the left-child condition without
comparing resolved instruction pairs or constructing execution traces. -/
theorem graph_safeNop : graph.safeNop false = true := by decide +kernel

/-- The normalized tree resolves every site as the original decoder does. -/
theorem normalized_instruction_eq (i : Nat) :
    normalizedGraph.instruction? id i = graph.instruction? id i :=
  eq_of_heq (graph.normalizeNop_instruction? graph_safeNop id i)

/-- The normalized tree has exactly the original logical program. -/
theorem normalized_program_eq : normalizedGraph.programWithFallback id (fun _ => .halt) = logicalProgram :=
  eq_of_heq (graph.normalizeNop_program graph_safeNop id (fun _ => .halt))

theorem normalized_halting_iff_native :
    OpenTuring.PartialRun.Halts
      (OpenTuring.RegisterMachine.step (normalizedGraph.programWithFallback id (fun _ => .halt))) logicalStart ↔
      OpenTuring.Machine.Simulation.Terminates step start := by
  rw [normalized_program_eq]
  exact logical_halting_iff_native

end Berkeley_279.Native.Decoder
