module

public import NF130.Table
public import OpenTuring.Machine.Binary.Terminal.Accessibility

/-! Control graph coverage, not reachability on the actual blank-tape run. -/
@[expose] public section
namespace NF130

abbrev GraphAccessible := machine.GraphAccessible 0

set_option maxRecDepth 10000 in
theorem all_accessible : ∀ q : Option (Fin 130), GraphAccessible q :=
  machine.all_accessible_of_mask 0 (by decide +kernel)

end NF130
