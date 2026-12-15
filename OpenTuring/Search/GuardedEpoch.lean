module
public import OpenTuring.Search.QueueFairness

/-! A scheduler whose guard stops a search, or permits one whole epoch.
The guard can be a proposition; no decision procedure is required. -/
@[expose] public section
namespace OpenTuring.Search.GuardedEpoch
open OpenTuring.Machine.Simulation
variable {E : Type u} (found : E → Prop) (following : E → E)

noncomputable def next (e : E) : Option E := by
  classical
  exact if found e then none else some (following e)

/-- A successful guard halts the implementation. A miss must consume a
positive number of steps and reestablish the entire next frame. -/
theorem simulation {C : Type v} {step : C → Option C} (native : E → C)
    (halt : ∀ e, found e → PartialRun.Halts step (native e))
    (advance : ∀ e, ¬found e → ∃ n, 0 < n ∧
      PartialRun.advance step (native e) n = some (native (following e))) :
    SegmentSimulation (next found following) step (fun e c => c = native e) where
  halt := by
    classical
    rintro e _ rfl stopped
    exact halt e (by simpa [next] using stopped)
  advance := by
    classical
    rintro e f _ rfl moved
    by_cases hit : found e
    · simp [next, hit] at moved
    · simp [next, hit] at moved
      subst f
      obtain ⟨n, pos, run⟩ := advance e hit
      exact ⟨n, _, pos, run, rfl⟩

/-- To guarantee discovery without knowing the changing payload, exhibit
an index where all payloads succeed. Every miss advances one index. -/
theorem halts_iff {P : Prop} (index : E → Nat) (initial : E) (start : index initial = 0)
    (succ : ∀ e, index (following e) = index e + 1)
    (sound : ∀ e, found e → P)
    (complete : P → ∃ k, ∀ e, index e = k → found e) :
    PartialRun.Halts (next found following) initial ↔ P := by
  classical
  constructor
  · rintro ⟨_, terminal, _, stopped⟩
    exact sound terminal (by simpa [next] using stopped)
  · intro p
    obtain ⟨k, detects⟩ := complete p
    apply (Terminates.iff_halts _ _).mp
    refine QueueFairness.seek index (fun _ => 0) ?_ k initial (by rw [start]; exact Nat.zero_le _) ?_
    · intro s t h
      by_cases hit : found s
      · simp [next, hit] at h
      · simp [next, hit] at h
        subst t
        simp [succ]
    · intro t h _
      exact .stop (by simp [next, detects t h])

end OpenTuring.Search.GuardedEpoch
