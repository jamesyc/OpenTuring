module
public import Berkeley_279.Machine.GraphHalting
public import Berkeley_279.Machine.DecoderCertified
open OpenTuring.Machine.Simulation (Terminates)
@[expose] public section

namespace Berkeley_279.Native.Decoder

open OpenTuring.Machine.Packed

/-- Complete physical simulation of the explicit, decoded register graph.
This statement makes no claim that the graph is the abstract proof enumerator. -/
theorem graph_blank_halting_iff :
    OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Berkeley_279.Machine.machine) blank ↔ Terminates step start :=
  graph_blank_halting_iff_of every_site

end Berkeley_279.Native.Decoder
