module

public import OpenTuring.Machine.Simulation

/-! Simulations permitting silent steps with an explicit well-founded descent. -/

@[expose] public section

namespace OpenTuring.Machine.Simulation

open OpenTuring.PartialRun

/-- A source step may consume no target transition only if the supplied rank
strictly decreases. The rank can depend on both related configurations; its
well-founded relation need not be the natural-number order. -/
structure StutteringSimulation {S : Type u} {C : Type v} {Rank : Sort w}
    (source : S → Option S) (target : C → Option C) (frame : S → C → Prop)
    (rank : S → C → Rank) (smaller : Rank → Rank → Prop) : Prop where
  wellFounded : WellFounded smaller
  halt : ∀ {s c}, frame s c → source s = none → Halts target c
  advance : ∀ {s t c}, frame s c → source s = some t →
    ∃ n d, PartialRun.advance target c n = some d ∧ frame t d ∧
      (n = 0 → smaller (rank t d) (rank s c))

namespace StutteringSimulation

variable {S : Type u} {C : Type v} {Rank : Sort w}
  {source : S → Option S} {target : C → Option C} {frame : S → C → Prop}
  {rank : S → C → Rank} {smaller : Rank → Rank → Prop}
  (sim : StutteringSimulation source target frame rank smaller)

include sim

/-- Finite source termination transfers even when some simulated segments are empty. -/
theorem halts_of_terminates {s c} (related : frame s c) (stops : Terminates source s) :
    Halts target c := by
  apply halts_of_segments (source := source) (target := target) (frame := frame) sim.halt _ stops related
  intro s t c related edge
  obtain ⟨n, d, ran, next, _⟩ := sim.advance related edge
  exact ⟨n, d, ran, next⟩

/-- Target termination reflects source termination: positive segments decrease
the remaining target run, and empty segments decrease the independent rank. -/
theorem terminates_of_halts {s c} (related : frame s c) (stops : Halts target c) :
    Terminates source s := by
  have backward (n : Nat) : ∀ (value : Rank) (s : S) (c terminal : C),
      rank s c = value → frame s c → PartialRun.advance target c n = some terminal →
      target terminal = none → Terminates source s := by
    induction n using Nat.strongRecOn with
    | ind n previous =>
      intro value
      induction value using sim.wellFounded.induction with
      | h value lower =>
        intro s c terminal ranked related ran stopped
        cases edge : source s with
        | none => exact .stop edge
        | some t =>
          obtain ⟨k, d, initialRun, next, descends⟩ := sim.advance related edge
          obtain ⟨bound, rest⟩ := remaining_of_halted_run initialRun ran stopped
          apply Terminates.advance edge
          by_cases silent : k = 0
          · have decreases : smaller (rank t d) value := ranked ▸ descends silent
            exact lower (rank t d) decreases t d terminal rfl next
              (by simpa [silent] using rest) stopped
          · have positive : 0 < k := Nat.pos_of_ne_zero silent
            have shorter : n - k < n := Nat.sub_lt
              (Nat.lt_of_lt_of_le positive bound) positive
            exact previous (n - k) shorter (rank t d) t d terminal rfl next rest stopped
  obtain ⟨n, terminal, ran, stopped⟩ := stops
  exact backward n (rank s c) s c terminal rfl related ran stopped

theorem halts_iff {s c} (related : frame s c) : Halts target c ↔ Halts source s := by
  constructor
  · intro h
    exact (Terminates.iff_halts source s).mp (sim.terminates_of_halts related h)
  · intro h
    exact sim.halts_of_terminates related ((Terminates.iff_halts source s).mpr h)

end StutteringSimulation

/-- A positive-segment simulation satisfies any well-founded stuttering contract;
its descent obligation is vacuous because every segment is nonempty. -/
theorem SegmentSimulation.stuttering {S : Type u} {C : Type v} {Rank : Sort w}
    {source : S → Option S} {target : C → Option C} {frame : S → C → Prop}
    (sim : SegmentSimulation source target frame) (rank : S → C → Rank)
    (smaller : Rank → Rank → Prop) (wellFounded : WellFounded smaller) :
    StutteringSimulation source target frame rank smaller where
  wellFounded := wellFounded
  halt := sim.halt
  advance := by
    intro s t c related edge
    obtain ⟨n, d, positive, ran, next⟩ := sim.advance related edge
    exact ⟨n, d, ran, next, fun zero => False.elim (by omega)⟩

end OpenTuring.Machine.Simulation
