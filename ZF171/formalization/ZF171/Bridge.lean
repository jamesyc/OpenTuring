module

public import OpenTuring.Machine.Binary.Terminal.Projection
public import ZF171.Zipper
public import ZF171.Verification.Model

/-!
# Equality of the two machine presentations

The linear table used with Mathlib tapes and the decision tree used by the
decoder certificates give the same result on each scanned state and bit.
The executable zipper relates the two presentations step by step. The shared
projection forgets the terminal write and move.
-/

@[expose] public section

namespace ZF171

def portAction (a : OpenTuring.Machine.Binary.Terminal.Transition 171) : Option (Action (Fin 171)) :=
  a.next.map fun q =>
    ⟨a.write, a.dir.toTape, q⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem table_eq_port : ∀ (q : Fin 171) (b : Bool),
    table q b = portAction (Verification.candidate.trans q b) := by
  decide +kernel

theorem candidate_table : Verification.candidate.partialTable = Transition.toBinary table := by
  funext q b
  simp only [OpenTuring.Machine.Binary.Terminal.TM.partialTable, Transition.toBinary, table_eq_port,
    portAction, OpenTuring.Machine.Binary.Terminal.Transition.toAction, Option.map_map, Function.comp_def,
    OpenTuring.Machine.Binary.Direction.ofTape_toTape]

theorem port_run (n : Nat) :
    (Verification.candidate.zsteps n OpenTuring.Machine.Binary.Terminal.ZConfig.init).project =
      zrun blankZipper n := by
  rw [OpenTuring.Machine.Binary.Terminal.TM.project_blank, candidate_table]
  rfl

theorem halts_iff_port : Halts ↔ Verification.candidate.Halts := by
  rw [OpenTuring.Machine.Binary.Terminal.TM.halts_iff_partialTable, candidate_table]
  apply exists_congr
  intro k
  have bridge := (zrun_projects blankZipper k).symm
  change run k = _ at bridge
  rw [bridge, Option.map_eq_none_iff]
  rfl

end ZF171
