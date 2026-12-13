module

public import OpenTuring.Machine.Simulation
public import OpenTuring.RegisterMachine.JumpPath

@[expose] public section

namespace OpenTuring.RegisterMachine

open OpenTuring.Machine.Simulation (SegmentSimulation Terminates)

variable {R : Type u} {Q : Type v}

/-- Inline a whole jump chain when the budget reaches a non-jump row.
A chain that exhausts the budget keeps its original first instruction. -/
def compressJumps (source : Program R Q) (fuel : Nat) : Program R Q := fun q =>
  match source q with
  | .jmp dst =>
    let result := followJumps (some ∘ source) fuel dst
    if result.reason = .nonJump then source result.label else .jmp dst
  | op => op

theorem compressJumps_path (source : Program R Q) (fuel : Nat) (q : Q) :
    ∃ last, JumpPath (some ∘ source) (fun _ => True) q last ∧
      compressJumps source fuel q = source last := by
  cases row : source q with
  | inc | decNZ | halt => exact ⟨q, .refl _, by simp [compressJumps, row]⟩
  | jmp dst =>
    let result := followJumps (some ∘ source) fuel dst
    by_cases ready : result.reason = .nonJump
    · have path := (followJumps_spec (some ∘ source) (fun _ => True)
        (fun _ _ => trivial) fuel dst trivial).2
      exact ⟨result.label, .step trivial (congrArg some row) path, by
        simp [compressJumps, row, result, ready]⟩
    · exact ⟨q, .refl _, by simp [compressJumps, row, result, ready]⟩

/-- Each successful compressed transition advances at least one original step.
A compressed halt replays the skipped jumps and reaches an original halt. -/
theorem compressJumps_simulation [DecidableEq R] (source : Program R Q) (fuel : Nat) :
    SegmentSimulation (step (compressJumps source fuel)) (step source) Eq where
  halt := by
    rintro s _ rfl stopped
    obtain ⟨last, path, row⟩ := compressJumps_path source fuel s.pc
    obtain ⟨n, ran⟩ := path.run source (fun _ h => Option.some.inj h) s.regs
    exact ⟨n, ⟨last, s.regs⟩, ran, by simpa only [step, row] using stopped⟩
  advance := by
    rintro s t _ rfl moved
    obtain ⟨last, path, row⟩ := compressJumps_path source fuel s.pc
    obtain ⟨n, ran⟩ := path.run source (fun _ h => Option.some.inj h) s.regs
    exact ⟨n + 1, t, Nat.zero_lt_succ _, by
      have advanced : OpenTuring.PartialRun.advance (step source) s n = some ⟨last, s.regs⟩ := ran
      rw [OpenTuring.PartialRun.advance_succ, advanced]
      change step source ⟨last, s.regs⟩ = some t
      simpa only [step, row] using moved, rfl⟩

theorem halts_compressJumps_iff [DecidableEq R] (source : Program R Q) (fuel : Nat) (s : State R Q) :
    OpenTuring.PartialRun.Halts (step (compressJumps source fuel)) s ↔ OpenTuring.PartialRun.Halts (step source) s :=
  ((compressJumps_simulation source fuel).halts_iff rfl).symm

/-- In a region containing only jumps and closed under them, compression
always exhausts its budget. -/
theorem compressJumps_eq_on_jump_region (source : Program R Q) (live : Q → Prop)
    (loops : ∀ q, live q → ∃ dst, live dst ∧ source q = .jmp dst)
    (fuel : Nat) (q : Q) (inside : live q) :
    compressJumps source fuel q = source q := by
  have exhausts (n : Nat) (start : Q) (h : live start) :
      (followJumps (some ∘ source) n start).reason = .budget := by
    induction n generalizing start with
    | zero => rfl
    | succ n ih =>
      obtain ⟨dst, dstLive, row⟩ := loops start h
      simpa only [followJumps, Function.comp_apply, row] using ih dst dstLive
  obtain ⟨dst, dstLive, row⟩ := loops q inside
  simp only [compressJumps, row, exhausts fuel dst dstLive]
  rfl

/-- A closed jump-only region allows no reachable halt. -/
theorem not_halts_on_jump_region [DecidableEq R] (source : Program R Q) (live : Q → Prop)
    (loops : ∀ q, live q → ∃ dst, live dst ∧ source q = .jmp dst)
    (s : State R Q) (inside : live s.pc) : ¬ OpenTuring.PartialRun.Halts (step source) s := by
  rintro ⟨n, finish, ran, stopped⟩
  have retained : live finish.pc := OpenTuring.PartialRun.invariant
    (P := fun t : State R Q => live t.pc) (fun {a b} alive moved => by
      obtain ⟨dst, dstLive, row⟩ := loops a.pc alive
      have same : b = ⟨dst, a.regs⟩ := (Option.some.inj (by
        simpa only [step, row] using moved)).symm
      exact same ▸ dstLive) inside ran
  obtain ⟨_, _, row⟩ := loops finish.pc retained
  simp [step, row] at stopped

end OpenTuring.RegisterMachine
