module

public import NFCS149.Table
public import OpenTuring.Machine.Binary.Terminal.Projection

/-! The native machine and its exact halting location.
`Halts` includes the final transition into the terminal state. The auxiliary
partial runner records that same transition by becoming undefined. -/

@[expose] public section
namespace NFCS149
open OpenTuring OpenTuring.Machine

def Halts : Prop := machine.Halts

def partialTable : Binary.Transition (Fin 149) := machine.partialTable

def partialRun (n : Nat) : Option (Binary.Zipper (Fin 149)) :=
  PartialRun.advance (Binary.Zipper.step partialTable) (Binary.Zipper.blank 0) n

theorem partial_row_terminal (q : Fin 149) (b : Bool) :
    partialTable q b = none ↔ q = 44 ∧ b = false := by
  simpa only [partialTable, Binary.Terminal.TM.partialTable,
    Binary.Terminal.Transition.toAction, Option.map_eq_none_iff] using terminal_iff q b

theorem halts_iff_partial : Halts ↔ ∃ n, partialRun n = none :=
  machine.halts_iff_partialTable

/-- Halting is equivalent to a reached visit to the actual terminal arm. -/
theorem halts_iff_reaches : Halts ↔ ∃ n c,
    partialRun n = some c ∧ c.state = 44 ∧ c.head = false := by
  rw [halts_iff_partial]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨n, _, c, hc, terminal⟩ := (PartialRun.none_iff _ _ k).mp hk
    have row : partialTable c.state c.head = none := by
      simpa only [Binary.Zipper.step, Option.map_eq_none_iff] using terminal
    exact ⟨n, c, hc, (partial_row_terminal _ _).mp row⟩
  · rintro ⟨n, c, hc, hq, hb⟩
    refine ⟨n + 1, (PartialRun.none_iff _ _ (n + 1)).mpr ?_⟩
    refine ⟨n, Nat.lt_succ_self n, c, hc, ?_⟩
    simp only [Binary.Zipper.step, Option.map_eq_none_iff]
    exact (partial_row_terminal _ _).mpr ⟨hq, hb⟩

end NFCS149
