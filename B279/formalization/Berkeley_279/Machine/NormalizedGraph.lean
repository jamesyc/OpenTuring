module
public import Berkeley_279.Machine.DecoderData
public import OpenTuring.RegisterMachine.Tree.NormalizeNop
@[expose] public section

namespace Berkeley_279.Native.Decoder

open OpenTuring.RegisterMachine

def normalizedGraph : ProgramTree 9 := graph.normalizeNop

theorem normalizedGraph_size : normalizedGraph.size = count := graph_size

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem normalizedGraph_wellFormed : normalizedGraph.wellFormed = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem normalizedGraph_depths : normalizedGraph.requiredDepths = (0, 0) := by decide +kernel

end Berkeley_279.Native.Decoder
