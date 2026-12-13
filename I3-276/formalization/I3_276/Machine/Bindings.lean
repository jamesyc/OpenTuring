module
public import I3_276.Literal
@[expose] public section

open I3_276.Shared

open OpenTuring

namespace I3_276

open OpenTuring.Machine.Packed

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem literal_binding :
    machine.workingStates = 276 ∧ literal.size = 552 ∧
    (literal.toList.zipIdx.all fun (row, i) => machine.table.lookup i == row) = true ∧
    (literal.toList.all fun row => row / 4 ≤ 276) = true ∧
    (literal.toList.zipIdx.filter fun (row, _) => row / 4 == 276) = [(4 * 276 + 1, 214)] := by
  decide +kernel

end I3_276
