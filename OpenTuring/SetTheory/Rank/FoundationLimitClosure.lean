module
public import OpenTuring.SetTheory.Rank.FoundationSemantics

/-! Finite pair operations below a successor-closed cumulative rank. -/
@[expose] public section

namespace OpenTuring.SetTheory.Rank

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- At a limit height, Kuratowski pairing stays below that height. -/
theorem kpair_mem_level {h : Ordinal V} (limit : ∀ α < h, α.succ < h) {x y : V}
    (hx : x ∈ cumulativeLevel h.val) (hy : y ∈ cumulativeLevel h.val) :
    ⟨x, y⟩ₖ ∈ cumulativeLevel h.val := by
  obtain ⟨a, ha, xa⟩ := (mem_cumulativeLevel h).mp hx
  obtain ⟨b, hb, yb⟩ := (mem_cumulativeLevel h).mp hy
  let α := (IsOrdinal.of_mem ha).toOrdinal
  let β := (IsOrdinal.of_mem hb).toOrdinal
  let γ := max α β
  have below : γ < h := max_lt_iff.mpr ⟨ha, hb⟩
  have xIn : x ∈ cumulativeLevel γ.succ.val := by
    rw [OpenTuring.SetTheory.Rank.level_succ]
    exact mem_power_iff.mpr (subset_trans xa (cumulativeLevel_mono (le_max_left α β)))
  have yIn : y ∈ cumulativeLevel γ.succ.val := by
    rw [OpenTuring.SetTheory.Rank.level_succ]
    exact mem_power_iff.mpr (subset_trans yb (cumulativeLevel_mono (le_max_right α β)))
  have single : ({x} : V) ∈ cumulativeLevel γ.succ.succ.val := by
    rw [OpenTuring.SetTheory.Rank.level_succ]
    exact mem_power_iff.mpr (by intro z hz; exact (mem_singleton_iff.mp hz).symm ▸ xIn)
  have double : ({x, y} : V) ∈ cumulativeLevel γ.succ.succ.val := by
    rw [OpenTuring.SetTheory.Rank.level_succ]
    apply mem_power_iff.mpr
    intro z hz
    rcases mem_insert.mp hz with rfl | last
    · exact xIn
    · exact (mem_singleton_iff.mp last).symm ▸ yIn
  exact cumulativeLevel_mono (le_of_lt (limit _ (limit _ (limit _ below)))) _
    (by rw [OpenTuring.SetTheory.Rank.level_succ]; exact mem_power_iff.mpr (by
      intro z hz
      rcases mem_insert.mp (show z ∈ ({ {x}, {x,y} } : V) from hz) with rfl | last
      · exact single
      · exact (mem_singleton_iff.mp last).symm ▸ double))

end OpenTuring.SetTheory.Rank
