module
public import I3_276.Search.Layout
public import I3_276.Search.Simulation
public import I3_276.Machine.CertifiedGraph
public import I3_276.Machine.Startup
open OpenTuring.Machine.Simulation (Terminates)
@[expose] public section

open I3_276.Shared

open OpenTuring
namespace I3_276.Search
open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed VM

set_option maxRecDepth 4096 in
theorem literal_iff_source : OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step machine) blank ↔
    Terminates (sourceStep sourceCode) (stateOf (labelPC .entry) (fun _ => 0)) := by
  rw [Terminates.iff_halts]
  apply scheduler_halting_iff.trans
  apply (source_simulation Decoder.checked).halts_iff
  refine ⟨by decide,134,?_⟩
  change schedulerFrame = physical _ (Decoder.addr 0) 134
  rw [Decoder.addr_zero]
  decide +kernel
end I3_276.Search
