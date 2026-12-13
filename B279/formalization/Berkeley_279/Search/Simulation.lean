/- Adapted from the Apache-2.0 ZF171 register-enumerator simulation.
The AX branch now executes the exact Berkeley literal prefix before the inherited AX subtree.
-/
module
public import Berkeley_279.Search.EmitterSimulation
import Mathlib.Tactic.Set
open OpenTuring.Encoding.Pairing

@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Berkeley_279.Search
open OpenTuring OpenTuring.RegisterMachine
open OpenTuring.Calculus.CGB2
open OpenTuring.Calculus.CGB2.BeforeAX (enumStep_decode_nonAx enumStep_decode_ax)
open TreeData

abbrev modifiedStepCmd := (stepCommand nativeOperations) Source.extraAxioms
abbrev modifiedEnumStep := (stepEnumerator nativeOperations) Source.extraAxioms
abbrev modifiedAX := ProgramTree.normalizeNop Native.Decoder.node271

theorem modifiedAX_runs (np t w a d h pl : Nat) :
    let p1 := Cantor.unpair pl
    let p2 := Cantor.unpair p1.2
    let d2 := d + p2.1
    let h2 := h + p1.1
    let mem' := (modifiedStepCmd (.ax a p2.1 p1.1) ⟨t,w,d,h⟩).getD ⟨0,0,0,0⟩
    SubExecNat modifiedAX (Berkeley_279.Search.registers np t w a d h 0 0 pl)
      (if a = d2 then .norm else .brk 1)
      (Berkeley_279.Search.registers np (if a = h2 then 0 else cAxG a d2 h2) mem'.w 0 0 0 0 0 p2.2) := by
  intro p1 p2 d2 h2 mem'
  have first := Emitter.prefix_runs np t w a d h pl
  have second := registerNode_164_runs np Source.axiom4.code
    (Cantor.pair Source.axiom3.code (Cantor.pair Source.axiom2.code (Cantor.pair Source.axiom1.code (Cantor.pair t w))))
    a d h pl
  change SubExecNat (.node 7212 Emitter.tree registerNode_164) _ _ _
  by_cases matchD : a = d2
  · rw [ite_eq_left matchD]
    have second' := second
    dsimp only at second'
    rw [ite_eq_left matchD] at second'
    exact subExecNat_nodeSeqNorm first second'
  · rw [ite_eq_right matchD]
    have second' := second
    dsimp only at second'
    rw [ite_eq_right matchD] at second'
    exact subExecNat_nodeSeqBrk (by decide) first second'

/-! ## 5. Single-Step Simulation (`modifiedEnumStep` ↔ `registerDAG.programWithFallback id (fun _ => .halt)`) & Main Theorem -/

def storeToRegs (st : (EnumeratorState Nat)) : Fin registerCount → ℕ :=
  Berkeley_279.Search.registers st.np st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0 st.pl

theorem modifiedEnumStep_sim_recordProgNat (st : (EnumeratorState Nat)) :
    match modifiedEnumStep st with
    | none => OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt))) ⟨⟨21, by decide⟩, storeToRegs st⟩
    | some st' =>
      RMReachesPos ⟨⟨21, by decide⟩, storeToRegs st⟩ ⟨⟨21, by decide⟩, storeToRegs st'⟩ := by
  have hsub_31 : ProgramTree.subtree registerDAG [false] = some registerNode_30 := rfl
  have hloc_31 : registerDAG.locate [false] 0 = some 0 := rfl
  have htgt_31 : ProgramTree.exitTarget registerDAG [false] .norm = some ⟨21, by decide⟩ := by decide +kernel
  have hsub_50 : ProgramTree.subtree registerDAG [true, false, false] = some registerNode_49 := rfl
  have hloc_50 : registerDAG.locate [true, false, false] 0 = some 21 := rfl
  have htgt_50 : ProgramTree.exitTarget registerDAG [true, false, false] .norm = some ⟨38, by decide⟩ := by
    decide +kernel
  have hsub_181 : ProgramTree.subtree registerDAG [true, false, true, false] = some registerNode_172 := rfl
  have hloc_181 : registerDAG.locate [true, false, true, false] 0 = some 38 := rfl
  have htgt_181_norm : ProgramTree.exitTarget registerDAG [true, false, true, false] .norm =
      some ⟨7324, by decide⟩ := by decide +kernel
  have htgt_181_cont : ProgramTree.exitTarget registerDAG [true, false, true, false] (.cont 1) =
      some ⟨21, by decide⟩ := by decide +kernel
  have hsub_182 : ProgramTree.subtree registerDAG [true, false, true, true] = some registerNode_173 := rfl
  have hloc_182 : registerDAG.locate [true, false, true, true] 0 = some 7324 := rfl
  have htgt_182_norm : ProgramTree.exitTarget registerDAG [true, false, true, true] .norm =
      some ⟨7331, by decide⟩ := by decide +kernel
  have hsub_36 : ProgramTree.subtree registerDAG [true, true] = some registerNode_21 := rfl
  have hloc_36 : registerDAG.locate [true, true] 0 = some 7331 := rfl
  have htgt_36_cont : ProgramTree.exitTarget registerDAG [true, true] (.cont 2) =
      some ⟨0, by decide⟩ := by decide +kernel
  set code := if st.pl = 0 then Cantor.pair 0 st.np else st.pl - 1
  set np' := if st.pl = 0 then st.np + 1 else st.np
  have hr50 := registerNode_49_runs st.np st.mem.t st.mem.w st.mem.d st.mem.h st.pl
    [true, false, false] ⟨21, by decide⟩ hsub_50 hloc_50 ⟨38, by decide⟩ htgt_50
  cases htag : Cantor.unpairLeft code with
  | zero =>
    rw [htag] at hr50
    have h181 := subExecNat_nodeLeftBrk1 (r := registerNode_171) (n := 7286)
      (subExecNat_decZero (regs := Berkeley_279.Search.registers np' st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0
        (Cantor.unpairRight code))
        ⟨3, by decide⟩ rfl)
      [true, false, true, false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨7324, by decide⟩ htgt_181_norm
    have h182 := registerNode_173_runs np' st.mem.t st.mem.w st.mem.d st.mem.h (Cantor.unpairRight code)
      [true, false, true, true] ⟨7324, by decide⟩ hsub_182 hloc_182 ⟨7331, by decide⟩ htgt_182_norm
    have h36_sub : SubExecNat registerNode_21
        (Berkeley_279.Search.registers np' st.mem.h st.mem.w 0 st.mem.d (st.mem.t + st.mem.h) 0 0 (Cantor.unpairRight code)) (.cont 2)
        (Berkeley_279.Search.registers np' st.mem.h st.mem.w 0 st.mem.d (st.mem.t + st.mem.h) 1 0 (Cantor.unpairRight code)) := by
      exact subExecNat_incContinue_eq (d := 2) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have h36 := h36_sub [true, true] ⟨7331, by decide⟩ hsub_36 hloc_36 ⟨0, by decide⟩ htgt_36_cont
    have hra3 := rmReachesPos_trans (rmReachesPos_trans (rmReachesPos_trans hr50 h181) h182) h36
    have h31 := registerNode_30_runs np' st.mem.h st.mem.w 0 st.mem.d (st.mem.t + st.mem.h) 1 (Cantor.unpairRight code)
    by_cases hsum : st.mem.t + st.mem.h = 1
    · have hc : modifiedEnumStep st = none :=
        ((enumStep_decode_nonAx Source.extraAxioms) st _ _ (decode_shift htag) (fun _ _ _ h => by cases h)).trans
          (congrArg (Option.map _) (show (stepCommand nativeOperations ⟨[]⟩) .shift st.mem = none from ite_eq_left hsum))
      rw [hc]
      exact rmHalts_of_reachesPos hra3 (h31.1 hsum [false] ⟨0, by decide⟩ hsub_31 hloc_31)
    · have hc : modifiedEnumStep st = some ⟨np', Cantor.unpairRight code, ⟨st.mem.h, Cantor.unpairRight st.mem.w, st.mem.d,
        Cantor.unpairLeft st.mem.w⟩⟩ :=
        ((enumStep_decode_nonAx Source.extraAxioms) st _ _ (decode_shift htag) (fun _ _ _ h => by cases h)).trans
          (congrArg (Option.map _) (show (stepCommand nativeOperations ⟨[]⟩) .shift st.mem =
            some ⟨st.mem.h, Cantor.unpairRight st.mem.w, st.mem.d, Cantor.unpairLeft st.mem.w⟩ from ite_eq_right hsum))
      rw [hc]
      exact rmReachesPos_trans hra3
        (h31.2 hsum [false] ⟨0, by decide⟩ hsub_31 hloc_31 ⟨21, by decide⟩ htgt_31)
  | succ k =>
    cases k with
    | zero =>
      rw [htag] at hr50
      have hdec3a : SubExecNat registerNode_50
          (Berkeley_279.Search.registers np' st.mem.t st.mem.w 1 st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) .norm
          (Berkeley_279.Search.registers np' st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) := by
        exact subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .parameter ⟨_, _, _, _, _, _, _, _, _⟩ _))
      have h173 : SubExecNat registerNode_165
          (Berkeley_279.Search.registers np' st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) .norm
          (Berkeley_279.Search.registers np' st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) :=
        subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨3, by decide⟩ rfl)
      set mem_mp := ((stepCommand nativeOperations ⟨[]⟩) (.mp (Cantor.unpairLeft (Cantor.unpairRight code))) st.mem).getD ⟨0, 0, 0, 0⟩
      have h178 := registerNode_168_runs np' st.mem.t st.mem.w st.mem.d st.mem.h (Cantor.unpairRight code)
      have h181 : SubExecNat registerNode_172
          (Berkeley_279.Search.registers np' st.mem.t st.mem.w 1 st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) (.cont 1)
          (Berkeley_279.Search.registers np' mem_mp.t mem_mp.w 0 mem_mp.d mem_mp.h 0 0 (Cantor.unpairRight (Cantor.unpairRight code))) :=
        subExecNat_nodeSeqContEsc hdec3a
          (subExecNat_nodeSeqContEsc (subExecNat_nodeSeqNorm h173 h178) (subExecNat_continueTo 3 _))
      have hr181 := h181 [true, false, true,
        false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont
      have hmp : modifiedEnumStep st = some ⟨np', Cantor.unpairRight (Cantor.unpairRight code), mem_mp⟩ :=
        ((enumStep_decode_nonAx Source.extraAxioms) st _ _ (decode_mp htag) (fun _ _ _ h => by cases h)).trans
          (congrArg (Option.map _) (step_mp_eq_some (Cantor.unpairLeft (Cantor.unpairRight code)) st.mem ⟨0, 0, 0, 0⟩))
      rw [hmp]
      exact rmReachesPos_trans hr50 hr181
    | succ a =>
      rw [htag] at hr50
      have hdec3a : SubExecNat registerNode_50
          (Berkeley_279.Search.registers np' st.mem.t st.mem.w (a + 2) st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) .norm
          (Berkeley_279.Search.registers np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) := by
        exact subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .parameter ⟨_, _, _, _, _, _, _, _, _⟩ _))
      have hdec3b : SubExecNat registerNode_50
          (Berkeley_279.Search.registers np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) .norm
          (Berkeley_279.Search.registers np' st.mem.t st.mem.w a st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) := by
        exact subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .parameter ⟨_, _, _, _, _, _, _, _, _⟩ _))
      set mem_ax := (modifiedStepCmd (.ax a (Cantor.unpairLeft (Cantor.unpairRight (Cantor.unpairRight code))) (Cantor.unpairLeft (Cantor.unpairRight code))) st.mem).getD ⟨0,
        0, 0, 0⟩
      set rest := Cantor.unpairRight (Cantor.unpairRight (Cantor.unpairRight code))
      have h174 := modifiedAX_runs np' st.mem.t st.mem.w a st.mem.d st.mem.h (Cantor.unpairRight code)
      have hax_gen :=
        (enumStep_decode_ax Source.extraAxioms) st a (Cantor.unpairLeft (Cantor.unpairRight (Cantor.unpairRight code))) (Cantor.unpairLeft (Cantor.unpairRight code)) rest
        (decode_ax htag)
      by_cases had : a = st.mem.d + Cantor.unpairLeft (Cantor.unpairRight (Cantor.unpairRight code))
      · have h174' : SubExecNat modifiedAX
            (Berkeley_279.Search.registers np' st.mem.t st.mem.w a st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) .norm
            (Berkeley_279.Search.registers np' (if a = st.mem.h + Cantor.unpairLeft (Cantor.unpairRight code) then 0
              else cAxG a (st.mem.d + Cantor.unpairLeft (Cantor.unpairRight (Cantor.unpairRight code))) (st.mem.h + Cantor.unpairLeft (Cantor.unpairRight code)))
              mem_ax.w 0 0 0 0 0 rest) := by
          have hex : (if a = st.mem.d + Cantor.unpairLeft (Cantor.unpairRight (Cantor.unpairRight code)) then (ProgramTree.Exit.norm : ProgramTree.Exit)
              else .brk 1) = .norm := ite_eq_left had
          rw [← hex]; exact h174
        have h165 : SubExecNat registerNode_165
            (Berkeley_279.Search.registers np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) .norm
            (Berkeley_279.Search.registers np' (if a = st.mem.h + Cantor.unpairLeft (Cantor.unpairRight code) then 0
              else cAxG a (st.mem.d + Cantor.unpairLeft (Cantor.unpairRight (Cantor.unpairRight code))) (st.mem.h + Cantor.unpairLeft (Cantor.unpairRight code)))
              mem_ax.w 0 0 0 0 0 rest) :=
          subExecNat_nodeSeqNorm hdec3b h174'
        set t_mid := if a = st.mem.h + Cantor.unpairLeft (Cantor.unpairRight code) then 0
          else cAxG a (st.mem.d + Cantor.unpairLeft (Cantor.unpairRight (Cantor.unpairRight code))) (st.mem.h + Cantor.unpairLeft (Cantor.unpairRight code))
        have hmp_ne : ∀ v : ℕ, (0 : ℕ) ≠ cI t_mid v := by intro v; unfold cI; omega
        have h168_raw := registerNode_168_runs np' t_mid mem_ax.w 0 0 rest
        have h168 : SubExecNat registerNode_168
            (Berkeley_279.Search.registers np' t_mid mem_ax.w 0 0 0 0 0 rest) .norm
            (Berkeley_279.Search.registers np' 0 mem_ax.w 0 (Cantor.unpairLeft rest) 0 0 0 (Cantor.unpairRight rest)) := by
          simpa [stepCommand, shiftMemory, axOutput, hmp_ne, Cantor.unpair, Cantor.unpairLeft, Cantor.unpairRight] using h168_raw
        have h179 : SubExecNat registerNode_169
            (Berkeley_279.Search.registers np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) .norm
            (Berkeley_279.Search.registers np' 0 mem_ax.w 0 (Cantor.unpairLeft rest) 0 0 0 (Cantor.unpairRight rest)) :=
          subExecNat_nodeSeqNorm h165 h168
        have h181 : SubExecNat registerNode_172
            (Berkeley_279.Search.registers np' st.mem.t st.mem.w (a + 2) st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) (.cont 1)
            (Berkeley_279.Search.registers np' 0 mem_ax.w 0 (Cantor.unpairLeft rest) 0 0 0 (Cantor.unpairRight rest)) :=
          subExecNat_nodeSeqContEsc hdec3a
            (subExecNat_nodeSeqContEsc h179 (subExecNat_continueTo 3 _))
        have hr181 := h181 [true, false, true,
          false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont
        have hax : modifiedEnumStep st = some ⟨np', Cantor.unpairRight rest, ⟨0, mem_ax.w, Cantor.unpairLeft rest, 0⟩⟩ := by
          simpa [had, np', mem_ax] using hax_gen
        rw [hax]
        exact rmReachesPos_trans hr50 hr181
      · have ht_eq : (if a = st.mem.h + Cantor.unpairLeft (Cantor.unpairRight code) then 0
            else cAxG a (st.mem.d + Cantor.unpairLeft (Cantor.unpairRight (Cantor.unpairRight code))) (st.mem.h + Cantor.unpairLeft (Cantor.unpairRight code))) =
              mem_ax.t := by
          dsimp only [mem_ax, modifiedStepCmd, stepCommand, shiftMemory, axOutput, prepare, stepCommand, shiftMemory, axOutput, Option.getD_some]
          by_cases hah : a = st.mem.h + Cantor.unpairLeft (Cantor.unpairRight code) <;> simp [had, hah]
        have hmd : mem_ax.d = 0 := rfl
        have hmh : mem_ax.h = 0 := rfl
        have h174' : SubExecNat modifiedAX
            (Berkeley_279.Search.registers np' st.mem.t st.mem.w a st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) (.brk 1)
            (Berkeley_279.Search.registers np' mem_ax.t mem_ax.w 0 mem_ax.d mem_ax.h 0 0 rest) := by
          have hex : (if a = st.mem.d + Cantor.unpairLeft (Cantor.unpairRight (Cantor.unpairRight code)) then (ProgramTree.Exit.norm : ProgramTree.Exit)
              else .brk 1) = .brk 1 := ite_eq_right had
          rw [← ht_eq, hmd, hmh, ← hex]; exact h174
        have h179 : SubExecNat registerNode_169
            (Berkeley_279.Search.registers np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) .norm
            (Berkeley_279.Search.registers np' mem_ax.t mem_ax.w 0 mem_ax.d mem_ax.h 0 0 rest) :=
          subExecNat_nodeLeftBrk1 (subExecNat_nodeSeqBrk (by decide) hdec3b h174')
        have h181 : SubExecNat registerNode_172
            (Berkeley_279.Search.registers np' st.mem.t st.mem.w (a + 2) st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) (.cont 1)
            (Berkeley_279.Search.registers np' mem_ax.t mem_ax.w 0 mem_ax.d mem_ax.h 0 0 rest) :=
          subExecNat_nodeSeqContEsc hdec3a
            (subExecNat_nodeSeqContEsc h179 (subExecNat_continueTo 3 _))
        have hr181 := h181 [true, false, true,
          false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont
        have hax : modifiedEnumStep st = some ⟨np', rest, mem_ax⟩ := by
          simpa [had, np', mem_ax] using hax_gen
        rw [hax]
        exact rmReachesPos_trans hr50 hr181


def enumeratorFrame (st : (EnumeratorState Nat)) : RegisterMachine.State (Fin registerCount) (Fin registerDAG.size) :=
  ⟨⟨21, by decide⟩, storeToRegs st⟩

theorem enumeratorSimulation : OpenTuring.Machine.Simulation.SegmentSimulation
    modifiedEnumStep (RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt)))
    (fun st s => s = enumeratorFrame st) where
  halt := by
    rintro st _ rfl stopped
    simpa only [stopped, enumeratorFrame] using modifiedEnumStep_sim_recordProgNat st
  advance := by
    rintro st st' _ rfl edge
    have segment := modifiedEnumStep_sim_recordProgNat st
    rw [edge] at segment
    obtain ⟨k, positive, run⟩ := segment
    exact ⟨k, enumeratorFrame st', positive, run, rfl⟩

theorem logicalHalts_iff_enumerator (st : (EnumeratorState Nat)) :
    OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt))) (enumeratorFrame st) ↔
      OpenTuring.Machine.Simulation.Terminates modifiedEnumStep st :=
  (enumeratorSimulation.halts_iff (s := st) rfl).trans
    (OpenTuring.Machine.Simulation.Terminates.iff_halts _ _).symm

end Berkeley_279.Search
