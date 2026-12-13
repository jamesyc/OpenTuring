module
public import I3_276.Search.SourceCode
public import I3_276.Machine.GraphHalting
@[expose] public section

open I3_276.Shared

namespace I3_276.Search

open OpenTuring OpenTuring.Machine.Packed I3_276.VM
open OpenTuring.Machine.Simulation (SegmentSimulation)
open OpenTuring.PartialRun (advance advance_succ_left)

def physical (s : State) (pc : String) (slack : Nat) : Configuration :=
  (frame pc 64 «variables»).decode (layout.values (fun i => s.regs (role i)) slack)

theorem role_inj {t : Nat} (ht : t < 11) (i : Nat) : role i = role t ↔ i = t := by
  have perms : ∀ (a b : Fin 11), role a.val = role b.val ↔ a.val = b.val := by decide +kernel
  have range : ∀ b : Fin 11, role b.val < 11 := by decide +kernel
  by_cases hi : i < 11
  · exact perms ⟨i,hi⟩ ⟨t,ht⟩
  · have bound : ¬ i < (#[0,10,6,2,5,8,3,7,1,4,9] : Array Nat).size := hi
    have outside : role i = 11 := by
      unfold role
      rw [Array.getElem?_eq_none (Nat.le_of_not_gt bound)]
      rfl
    have := range ⟨t,ht⟩
    dsimp only at this
    rw [outside]
    omega

/-- The decoder checks used to interpret the raw register graph. -/
abbrev DecoderCorrect := ∀ i, i < Decoder.count →
  verifySite (Decoder.addr i) (Decoder.decode (Decoder.cmd i)) = true ∧ Valid (Decoder.decode (Decoder.cmd i))

private def rawState (s : State) : Decoder.State :=
  ⟨s.pc, fun i => s.regs (role i)⟩

private def RawFrame (s : State) (raw : Decoder.State) : Prop :=
  raw = rawState s ∧ s.pc < Decoder.count

private theorem raw_write (s : State) (pc r value : Nat) (small : r < 11) :
    rawState (s.write pc (role r) value) =
      ⟨pc, OpenTuring.Store.set (rawState s).regs r value⟩ := by
  unfold rawState State.write
  congr 1
  funext i
  simp only [OpenTuring.Store.set, role_inj small i]

private theorem rowRegistersValid (pc : Nat) :
    match Decoder.cmd pc with
    | .inc r _ | .decNZ r _ _ => r < 11
    | _ => True := by
  have bound (field : Nat) : field % 11 < 11 := Nat.mod_lt _ (by decide)
  unfold Decoder.cmd
  dsimp only
  split <;> try trivial
  all_goals
    rename_i equation
    split at equation <;> simp_all
    exact equation.1 ▸ bound _

private theorem finish_edge {raw : Decoder.State} {t : State} {i : Nat}
    (bound : i < Decoder.count) (pc : t.pc = nextPC i)
    (first : Decoder.step raw = some ⟨i, (rawState t).regs⟩) :
    ∃ n d, 0 < n ∧ advance Decoder.step raw n = some d ∧ RawFrame t d := by
  have agrees {j k : Nat} (_ : j < Decoder.count) (row : jumpRows j = some (.jmp k)) :
      Decoder.program j = .jmp k := Option.some.inj row
  obtain ⟨n, further⟩ := (pcJumps i bound).run Decoder.program agrees (rawState t).regs
  refine ⟨n + 1, ⟨nextPC i, (rawState t).regs⟩, Nat.succ_pos _, ?_, ?_⟩
  · rw [advance_succ_left, first]
    exact further
  · exact ⟨by simp [rawState, pc], pc.symm ▸ nextPC_lt i bound⟩

/-- A folded instruction takes its raw instruction, followed by the verified
jump path at its destination. (Fin 12) contents differ only by the role map. -/
private theorem foldedSimulation : SegmentSimulation (sourceStep sourceCode) Decoder.step RawFrame where
  halt := by
    rintro s raw ⟨rfl, _⟩ stopped
    cases row : Decoder.cmd s.pc with
    | halt =>
      exact ⟨0, rawState s, rfl,
        by simp [Decoder.step, OpenTuring.RegisterMachine.step, Decoder.program, rawState, row]⟩
    | inc | jmp => simp [sourceStep_eq, sourceCode, row, encoded, OpenTuring.RegisterMachine.Instruction.map] at stopped
    | decNZ r zeroDst positive =>
      by_cases empty : s.regs (role r) = 0 <;>
        simp [sourceStep_eq, sourceCode, row, encoded, OpenTuring.RegisterMachine.Instruction.map, empty] at stopped
  advance := by
    rintro s t raw ⟨rfl, _⟩ moved
    have targets := Decoder.targets_valid s.pc
    have regs := rowRegistersValid s.pc
    cases row : Decoder.cmd s.pc with
    | inc r dst =>
      have eq : s.write (nextPC dst) (role r) (s.regs (role r) + 1) = t := by
        simpa [sourceStep_eq, sourceCode, row, encoded, OpenTuring.RegisterMachine.Instruction.map] using moved
      subst t
      have small : r < 11 := by simpa only [row] using regs
      apply finish_edge (i := dst) (by simpa only [row, OpenTuring.RegisterMachine.SuccessorsSatisfy] using targets) rfl
      rw [raw_write s (nextPC dst) r _ small]
      simp [Decoder.step, OpenTuring.RegisterMachine.step, Decoder.program, rawState, row]
    | decNZ r zeroDst positive =>
      have bounds : zeroDst < Decoder.count ∧ positive < Decoder.count := by
        simpa only [row, OpenTuring.RegisterMachine.SuccessorsSatisfy] using targets
      have small : r < 11 := by simpa only [row] using regs
      cases value : s.regs (role r) with
      | zero =>
        have eq : ({s with pc := nextPC zeroDst} : State) = t := by
          simpa [sourceStep_eq, sourceCode, row, encoded, OpenTuring.RegisterMachine.Instruction.map, value] using moved
        subst t
        apply finish_edge bounds.1 rfl
        simp [Decoder.step, OpenTuring.RegisterMachine.step, Decoder.program, rawState, row, value]
      | succ n =>
        have eq : s.write (nextPC positive) (role r) n = t := by
          simpa [sourceStep_eq, sourceCode, row, encoded, OpenTuring.RegisterMachine.Instruction.map, value] using moved
        subst t
        apply finish_edge bounds.2 rfl
        rw [raw_write s (nextPC positive) r _ small]
        simp [Decoder.step, OpenTuring.RegisterMachine.step, Decoder.program, rawState, row, value]
    | jmp dst =>
      have eq : ({s with pc := nextPC dst} : State) = t := by
        simpa [sourceStep_eq, sourceCode, row, encoded, OpenTuring.RegisterMachine.Instruction.map] using moved
      subst t
      apply finish_edge (i := dst) (by simpa only [row, OpenTuring.RegisterMachine.SuccessorsSatisfy] using targets) rfl
      simp [Decoder.step, OpenTuring.RegisterMachine.step, Decoder.program, rawState, row]
    | halt => simp [sourceStep_eq, sourceCode, row, encoded, OpenTuring.RegisterMachine.Instruction.map] at moved

def SourceFrame (s : State) (cfg : Configuration) : Prop :=
  s.pc < Decoder.count ∧ ∃ slack, cfg = physical s (Decoder.addr s.pc) slack

private theorem sourceFrame_iff {s : State} {c : Configuration} :
    SourceFrame s c ↔ ∃ raw, RawFrame s raw ∧ raw.pc < Decoder.count ∧ Decoder.frame raw c := by
  constructor
  · rintro ⟨bound, frame⟩
    exact ⟨rawState s, ⟨rfl, bound⟩, bound, frame⟩
  · rintro ⟨raw, ⟨rfl, bound⟩, _, frame⟩
    exact ⟨bound, frame⟩

/-- Compose the folded-to-raw simulation with the checked raw-to-tape one. -/
theorem source_simulation (sound : DecoderCorrect) :
    OpenTuring.Machine.Simulation.SegmentSimulation (sourceStep sourceCode)
      (OpenTuring.Machine.Packed.step machine) SourceFrame := by
  have sim := foldedSimulation.comp (Decoder.simulation sound)
  constructor
  · intro s c represented stopped
    exact
      sim.halt (sourceFrame_iff.mp represented) stopped
  · intro s t c represented moved
    obtain ⟨n, d, pos, ran, related⟩ := sim.advance (sourceFrame_iff.mp represented) moved
    exact ⟨n, d, pos, ran, sourceFrame_iff.mpr related⟩

end I3_276.Search
