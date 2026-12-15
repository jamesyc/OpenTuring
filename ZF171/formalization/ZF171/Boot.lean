module

public import ZF171.Bridge
public import ZF171.Verification.Boot

/-!
# The concrete boot certificate

The shared zipper replay tactic proves the exact zipper run. Projection
transfers it to the public machine defined on Mathlib tapes.
-/

@[expose] public section

namespace ZF171

def bits (s : String) : List Bool := s.toList.map (· == '1')

def booted : Zipper :=
  ⟨106, -8, bits "0110111111111111111111111111111111111110011110111111101110101010101010", true,
    bits "01111110"⟩

theorem zipper_boot : zrun blankZipper 7358 = some booted := by
  rw [← port_run, Verification.boot_zsteps]
  decide +kernel

/-- After exactly 7358 successful transitions, state 106 scans a one on the displayed tape. -/
theorem run_boot : run 7358 = some (ZF171.Zipper.project booted) := by
  have h := (zrun_projects blankZipper 7358).symm
  rw [zipper_boot] at h
  exact h

/-- Every configuration up to and including the boot checkpoint exists. -/
theorem no_halt_through_boot {k : Nat} (hk : k ≤ 7358) : run k ≠ none := by
  intro h
  obtain ⟨m, hm, c, hc, hu⟩ := (execute_none_iff table initial k).mp h
  have bad := (execute_none_iff table initial 7358).mpr
    ⟨m, Nat.lt_of_lt_of_le hm hk, c, hc, hu⟩
  change run 7358 = none at bad
  rw [run_boot] at bad
  contradiction

end ZF171
