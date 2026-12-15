module
import I0_387.SourceBoot

/-! Regression only: the physical proof enters at the joined frame directly. -/
namespace I0_387.SourceBoot
open I0_387.SourceControl

def initial : State := (sourceStart, List.replicate 9 0)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem join_exact : execute sourceStep 557 initial = some (77,joined) := by decide +kernel

end I0_387.SourceBoot
