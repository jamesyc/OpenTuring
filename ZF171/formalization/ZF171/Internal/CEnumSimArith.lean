/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import ZF171.Internal.RecordAxioms
public import ZF171.Internal.ArithVM
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Empty

/-! Full arithmetic simulation of the concrete ZF171 enumerator. -/

@[expose] public section

namespace ZF171.Internal
open OpenTuring.Arithmetic.Model.BinaryHistory ZF171.Verification
open OpenTuring.Calculus.CGB2.BeforeAX.Internal
open OpenTuring.Calculus.CGB2 OpenTuring.Arithmetic.Model OpenTuring.RegisterMachine.ModelReachability OpenTuring.FirstOrder

open OpenTuring.RegisterMachine (ProgramTree)
open ZF171.VM.TreeData

open _root_.FirstOrder _root_.FirstOrder.Language

section

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

noncomputable def storeToRegsA (A : Type) [L_arith.Structure A] (st : EnumeratorState A) :
    Fin registerCount → A :=
  ZF171.VM.registers st.np st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A) st.pl

open Classical in
theorem cEnumStep_sim_recordProgA (st : EnumeratorState A) :
    match stepEnumerator (arithmeticOperations A) ⟨[]⟩ st with
    | none =>
      ArithRMHalts A (nativeLogicalRegisterProgram) ⟨⟨21, by decide⟩, storeToRegsA A st⟩
    | some st' =>
      ∃ len a b : A,
        ArithRMReaches A (nativeLogicalRegisterProgram) len a b
          ⟨⟨21, by decide⟩, storeToRegsA A st⟩ ⟨⟨21, by decide⟩, storeToRegsA A st'⟩ := by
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
      some ⟨2618, by decide⟩ := by decide +kernel
  have htgt_181_cont : ProgramTree.exitTarget registerDAG [true, false, true, false] (.cont 1) =
      some ⟨21, by decide⟩ := by decide
  have hsub_182 : ProgramTree.subtree registerDAG [true, false, true, true] = some registerNode_173 := rfl
  have hloc_182 : registerDAG.locate [true, false, true, true] 0 = some 2618 := rfl
  have htgt_182_norm : ProgramTree.exitTarget registerDAG [true, false, true, true] .norm =
      some ⟨2625, by decide⟩ := by decide +kernel
  have hsub_36 : ProgramTree.subtree registerDAG [true, true] = some registerNode_21 := rfl
  have hloc_36 : registerDAG.locate [true, true] 0 = some 2625 := rfl
  have htgt_36_cont : ProgramTree.exitTarget registerDAG [true, true] (.cont 2) =
      some ⟨0, by decide⟩ := by decide +kernel
  set code := if st.pl = zeroA A then pairC A (zeroA A) st.np else subA A st.pl (ofNatA A 1)
  set np' := if st.pl = zeroA A then succA A st.np else st.np
  have h50 := registerNode_49_runsA hPA st.np st.mem.t st.mem.w st.mem.d st.mem.h st.pl
  rcases h50 [true, false, false] ⟨21, by decide⟩ hsub_50 hloc_50 ⟨38, by decide⟩ htgt_50 with
    ⟨l50, a50, b50, hr50⟩
  rcases pa_cases hPA (fstC A code) with hc0 | ⟨k, hck⟩
  · have hr50_0 : ArithRMReaches A (nativeLogicalRegisterProgram) l50 a50 b50
        ⟨⟨21, by decide⟩, storeToRegsA A st⟩
        ⟨⟨38, by decide⟩, ZF171.VM.registers np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h
          (zeroA A) (zeroA A) (sndC A code)⟩ := by
      rw [hc0] at hr50; exact hr50
    have hdec3 : SubExecA A registerNode_50
        (ZF171.VM.registers np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
          (sndC A code))
        (.brk 1)
        (ZF171.VM.registers np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
          (sndC A code)) :=
      subExecA_decZero hPA ⟨3, by decide⟩ rfl
    have h181 : SubExecA A registerNode_172
        (ZF171.VM.registers np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
          (sndC A code))
        .norm
        (ZF171.VM.registers np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
          (sndC A code)) :=
      subExecA_nodeLeftBrk1 hdec3
    rcases h181 [true, false, true,
      false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨2618, by decide⟩ htgt_181_norm with
      ⟨l181, a181, b181, hr181⟩
    have h182 := registerNode_173_runsA hPA np' st.mem.t st.mem.w st.mem.d st.mem.h (sndC A code)
    rcases h182 [true, false, true,
      true] ⟨2618, by decide⟩ hsub_182 hloc_182 ⟨2625, by decide⟩ htgt_182_norm with
      ⟨l182, a182, b182, hr182⟩
    have h36 : SubExecA A registerNode_21
        (ZF171.VM.registers np' st.mem.h st.mem.w (zeroA A) st.mem.d (addA A st.mem.t st.mem.h)
          (zeroA A) (zeroA A) (sndC A code))
        (.cont 2)
        (ZF171.VM.registers np' st.mem.h st.mem.w (zeroA A) st.mem.d (addA A st.mem.t st.mem.h)
          (ofNatA A 1) (zeroA A) (sndC A code)) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨np', st.mem.h, st.mem.w, (zeroA A), st.mem.d, (addA A st.mem.t st.mem.h), (zeroA A), (zeroA A), (sndC A code)⟩ (ofNatA A 1))]
      exact subExecA_incContinue hPA ⟨6, by decide⟩ 2 _
    rcases h36 [true, true] ⟨2625, by decide⟩ hsub_36 hloc_36 ⟨0, by decide⟩ htgt_36_cont with
      ⟨l36, a36, b36, hr36⟩
    rcases arithRMReaches_trans hPA _ hr50_0 hr181 with ⟨aa1, bb1, hra1⟩
    rcases arithRMReaches_trans hPA _ hra1 hr182 with ⟨aa2, bb2, hra2⟩
    rcases arithRMReaches_trans hPA _ hra2 hr36 with ⟨aa3, bb3, hra3⟩
    have h31 := registerNode_30_runsA hPA np' st.mem.h st.mem.w (zeroA A) st.mem.d
      (addA A st.mem.t st.mem.h) (ofNatA A 1) (sndC A code)
    by_cases hsum : addA A st.mem.t st.mem.h = ofNatA A 1
    · have hcstep : stepEnumerator (arithmeticOperations A) ⟨[]⟩ st = none := by
        have hdec : decodeStep (arithmeticOperations A) code = (.shift, sndC A code) := by
          simp only [decodeStep]; rw [ite_eq_left hc0]
        change Option.map (fun res : A × Memory A => (⟨np', res.1, res.2⟩ : EnumeratorState A))
          (stepWord (arithmeticOperations A) ⟨[]⟩ code st.mem) = _
        simp only [stepWord, hdec, stepCommand, arithmeticOperations, hsum, ↓reduceIte]
        rfl
      rw [hcstep]
      rcases h31.1 hsum [false] ⟨0, by decide⟩ hsub_31 hloc_31 with ⟨l31, a31, b31, sk, hr31, hhalt⟩
      rcases arithRMReaches_trans hPA _ hra3 hr31 with ⟨aa4, bb4, hra4⟩
      exact ⟨_, aa4, bb4, sk, hra4, hhalt⟩
    · have hcstep : stepEnumerator (arithmeticOperations A) ⟨[]⟩ st = some ⟨np', sndC A code,
          ⟨st.mem.h, sndC A st.mem.w, st.mem.d, fstC A st.mem.w⟩⟩ := by
        have hdec : decodeStep (arithmeticOperations A) code = (.shift, sndC A code) := by
          simp only [decodeStep]; rw [ite_eq_left hc0]
        change Option.map (fun res : A × Memory A => (⟨np', res.1, res.2⟩ : EnumeratorState A))
          (stepWord (arithmeticOperations A) ⟨[]⟩ code st.mem) = _
        simp only [stepWord, hdec, stepCommand, arithmeticOperations, hsum, ↓reduceIte]
        rfl
      rw [hcstep]
      rcases h31.2 hsum [false] ⟨0, by decide⟩ hsub_31 hloc_31 ⟨21, by decide⟩ htgt_31 with
        ⟨l31, a31, b31, hr31⟩
      rcases arithRMReaches_trans hPA _ hra3 hr31 with ⟨aa4, bb4, hra4⟩
      exact ⟨_, aa4, bb4, hra4⟩
  · rcases pa_cases hPA k with rfl | ⟨a, rfl⟩
    · have hfc1 : fstC A code = ofNatA A 1 := hck
      have hr50_1 : ArithRMReaches A (nativeLogicalRegisterProgram) l50 a50 b50
          ⟨⟨21, by decide⟩, storeToRegsA A st⟩
          ⟨⟨38, by decide⟩, ZF171.VM.registers np' st.mem.t st.mem.w (ofNatA A 1) st.mem.d st.mem.h
            (zeroA A) (zeroA A) (sndC A code)⟩ := by
        rw [hfc1] at hr50; exact hr50
      have hdec3a : SubExecA A registerNode_50
          (ZF171.VM.registers np' st.mem.t st.mem.w (ofNatA A 1) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code))
          .norm
          (ZF171.VM.registers np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code)) := by
        dsimp only [ZF171.VM.registers]
        rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .parameter ⟨np', st.mem.t, st.mem.w, (ofNatA A 1), st.mem.d, st.mem.h, (zeroA A), (zeroA A), (sndC A code)⟩ (zeroA A))]
        exact subExecA_decSucc hPA rfl
      have h175 : SubExecA A registerNode_165
          (ZF171.VM.registers np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code))
          .norm
          (ZF171.VM.registers np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code)) :=
        subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨3, by decide⟩ rfl)
      set mem_mp := (stepCommand (arithmeticOperations A) ⟨[]⟩ (.mp (fstC A (sndC A code))) st.mem).getD
        ⟨zeroA A, zeroA A, zeroA A, zeroA A⟩
      have h178 := registerNode_168_runsA hPA np' st.mem.t st.mem.w st.mem.d st.mem.h (sndC A code)
      have h179 : SubExecA A registerNode_169
          (ZF171.VM.registers np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code))
          .norm
          (ZF171.VM.registers np' mem_mp.t mem_mp.w (zeroA A) mem_mp.d mem_mp.h (zeroA A) (zeroA A)
            (sndC A (sndC A code))) :=
        subExecA_nodeSeqNorm hPA h175 h178
      have h180 : SubExecA A registerNode_171
          (ZF171.VM.registers np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code))
          (.cont 2)
          (ZF171.VM.registers np' mem_mp.t mem_mp.w (zeroA A) mem_mp.d mem_mp.h (zeroA A) (zeroA A)
            (sndC A (sndC A code))) :=
        subExecA_nodeSeqContEsc hPA h179 (subExecA_continueTo hPA 3 _)
      have h181 : SubExecA A registerNode_172
          (ZF171.VM.registers np' st.mem.t st.mem.w (ofNatA A 1) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code))
          (.cont 1)
          (ZF171.VM.registers np' mem_mp.t mem_mp.w (zeroA A) mem_mp.d mem_mp.h (zeroA A) (zeroA A)
            (sndC A (sndC A code))) :=
        subExecA_nodeSeqContEsc hPA hdec3a h180
      rcases h181 [true, false, true,
        false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont with
        ⟨l181, a181, b181, hr181⟩
      rcases arithRMReaches_trans hPA _ hr50_1 hr181 with ⟨aa, bb, hra⟩
      have hmp : stepEnumerator (arithmeticOperations A) ⟨[]⟩ st = some ⟨np', sndC A (sndC A code), mem_mp⟩ := by
        have hdec : decodeStep (arithmeticOperations A) code = (.mp (fstC A (sndC A code)), sndC A (sndC A code)) := by
          have hfc0 : fstC A code ≠ zeroA A := by
            rw [hfc1]; exact (basicLaws_of_model hPA).succ_ne_zero (zeroA A)
          simp only [decodeStep]
          rw [ite_eq_right hfc0, ite_eq_left hfc1]
        change Option.map (fun res : A × Memory A => (⟨np', res.1, res.2⟩ : EnumeratorState A))
          (stepWord (arithmeticOperations A) ⟨[]⟩ code st.mem) = _
        simp only [stepWord, hdec, mem_mp, stepCommand, arithmeticOperations]
        split_ifs <;> rfl
      rw [hmp]
      exact ⟨_, aa, bb, hra⟩
    · have ha_sub : subA A (fstC A code) (ofNatA A 2) = a := by
        apply pa_sub_eq_of_add_eq hPA
        rw [hck, show ofNatA A 2 = succA A (ofNatA A 1) from rfl, pa_succ_add hPA,
          show ofNatA A 1 = succA A (zeroA A) from rfl, pa_succ_add hPA, pa_zero_add hPA]
      have hr50_a : ArithRMReaches A (nativeLogicalRegisterProgram) l50 a50 b50
          ⟨⟨21, by decide⟩, storeToRegsA A st⟩
          ⟨⟨38, by decide⟩, ZF171.VM.registers np' st.mem.t st.mem.w (succA A (succA A a)) st.mem.d st.mem.h
            (zeroA A) (zeroA A) (sndC A code)⟩ := by
        rw [hck] at hr50; exact hr50
      have hdec3a : SubExecA A registerNode_50
          (ZF171.VM.registers np' st.mem.t st.mem.w (succA A (succA A a)) st.mem.d st.mem.h
            (zeroA A) (zeroA A) (sndC A code))
          .norm
          (ZF171.VM.registers np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h
            (zeroA A) (zeroA A) (sndC A code)) := by
        dsimp only [ZF171.VM.registers]
        rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .parameter ⟨np', st.mem.t, st.mem.w, (succA A (succA A a)), st.mem.d, st.mem.h, (zeroA A), (zeroA A), (sndC A code)⟩ (succA A a))]
        exact subExecA_decSucc hPA rfl
      have hdec3b : SubExecA A registerNode_50
          (ZF171.VM.registers np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h
            (zeroA A) (zeroA A) (sndC A code))
          .norm
          (ZF171.VM.registers np' st.mem.t st.mem.w a st.mem.d st.mem.h
            (zeroA A) (zeroA A) (sndC A code)) := by
        dsimp only [ZF171.VM.registers]
        rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .parameter ⟨np', st.mem.t, st.mem.w, (succA A a), st.mem.d, st.mem.h, (zeroA A), (zeroA A), (sndC A code)⟩ a)]
        exact subExecA_decSucc hPA rfl
      set mem_ax :=
        (stepCommand (arithmeticOperations A) ⟨[]⟩ (.ax a (fstC A (sndC A (sndC A code))) (fstC A (sndC A code))) st.mem).getD
        ⟨zeroA A, zeroA A, zeroA A, zeroA A⟩
      set rest := sndC A (sndC A (sndC A code))
      have hne0 : fstC A code ≠ zeroA A := by rw [hck]; exact (basicLaws_of_model hPA).succ_ne_zero _
      have hne1 : fstC A code ≠ ofNatA A 1 := by
        intro heq1
        rw [hck, show ofNatA A 1 = succA A (zeroA A) from rfl] at heq1
        exact (basicLaws_of_model hPA).succ_ne_zero a ((basicLaws_of_model hPA).succ_inj heq1)
      have hdec :
        decodeStep (arithmeticOperations A) code = (.ax a (fstC A (sndC A (sndC A code))) (fstC A (sndC A code)),
        rest) := by
        simp only [decodeStep]; rw [ite_eq_right hne0, ite_eq_right hne1, ha_sub]
      have h174 := registerNode_164_runsA hPA np' st.mem.t st.mem.w a st.mem.d st.mem.h (sndC A code)
      by_cases had : a = addA A st.mem.d (fstC A (sndC A (sndC A code)))
      · set t_mid := if a = addA A st.mem.h (fstC A (sndC A code)) then zeroA A
          else
            cAxGSwA A a (addA A st.mem.d (fstC A (sndC A (sndC A code)))) (addA A st.mem.h
            (fstC A (sndC A code)))
        have h174' : SubExecA A registerNode_164
            (ZF171.VM.registers np' st.mem.t st.mem.w a st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) .norm
            (ZF171.VM.registers np' t_mid mem_ax.w (zeroA A) (zeroA A) (zeroA A) (zeroA A) (zeroA A) rest) :=
              by
          have hex :
            (if a = addA A st.mem.d (fstC A (sndC A (sndC A code))) then (ProgramTree.Exit.norm : ProgramTree.Exit)
              else .brk 1) = .norm := ite_eq_left had
          rw [← hex]; exact h174
        have h165 : SubExecA A registerNode_165
            (ZF171.VM.registers np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) .norm
            (ZF171.VM.registers np' t_mid mem_ax.w (zeroA A) (zeroA A) (zeroA A) (zeroA A) (zeroA A) rest) :=
          subExecA_nodeSeqNorm hPA hdec3b h174'
        have hmp_ne : ∀ v : A, zeroA A ≠ cISwA A t_mid v := by
          intro v heq
          unfold cISwA at heq
          rw [show ofNatA A 4 = succA A (ofNatA A 3) from rfl, (basicLaws_of_model hPA).add_succ] at heq
          exact (basicLaws_of_model hPA).succ_ne_zero _ heq.symm
        have h168_raw := registerNode_168_runsA hPA np' t_mid mem_ax.w (zeroA A) (zeroA A) rest
        have h168 : SubExecA A registerNode_168
            (ZF171.VM.registers np' t_mid mem_ax.w (zeroA A) (zeroA A) (zeroA A) (zeroA A)
              (zeroA A) rest) .norm
            (ZF171.VM.registers np' (zeroA A) mem_ax.w (zeroA A) (fstC A rest) (zeroA A) (zeroA A) (zeroA A)
              (sndC A rest)) := by
          simpa [stepCommand, axOutput, arithmeticOperations, hmp_ne, pa_zero_add hPA, unpairC, fstC, sndC] using h168_raw
        have h179 : SubExecA A registerNode_169
            (ZF171.VM.registers np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) .norm
            (ZF171.VM.registers np' (zeroA A) mem_ax.w (zeroA A) (fstC A rest) (zeroA A) (zeroA A) (zeroA A)
              (sndC A rest)) :=
          subExecA_nodeSeqNorm hPA h165 h168
        have h180 : SubExecA A registerNode_171
            (ZF171.VM.registers np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) (.cont 2)
            (ZF171.VM.registers np' (zeroA A) mem_ax.w (zeroA A) (fstC A rest) (zeroA A) (zeroA A) (zeroA A)
              (sndC A rest)) :=
          subExecA_nodeSeqContEsc hPA h179 (subExecA_continueTo hPA 3 _)
        have h181 : SubExecA A registerNode_172
            (ZF171.VM.registers np' st.mem.t st.mem.w (succA A (succA A a)) st.mem.d st.mem.h (zeroA A)
              (zeroA A) (sndC A code)) (.cont 1)
            (ZF171.VM.registers np' (zeroA A) mem_ax.w (zeroA A) (fstC A rest) (zeroA A) (zeroA A) (zeroA A)
              (sndC A rest)) :=
          subExecA_nodeSeqContEsc hPA hdec3a h180
        rcases h181 [true, false, true,
          false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont with
          ⟨l181, a181, b181, hr181⟩
        rcases arithRMReaches_trans hPA _ hr50_a hr181 with ⟨aa, bb, hra⟩
        have hax : stepEnumerator (arithmeticOperations A) ⟨[]⟩ st = some ⟨np', sndC A rest, ⟨zeroA A, mem_ax.w, fstC A rest,
          zeroA A⟩⟩ := by
          change Option.map (fun res : A × Memory A => (⟨np', res.1, res.2⟩ : EnumeratorState A))
            (stepWord (arithmeticOperations A) ⟨[]⟩ code st.mem) = _
          simp only [stepWord, hdec, stepCommand, Option.map_some, parsedOutput, arithmeticOperations]
          simp [mem_ax, stepCommand, axOutput, rest, had]
        rw [hax]
        exact ⟨_, aa, bb, hra⟩
      · have ht_eq : (if a = addA A st.mem.h (fstC A (sndC A code)) then zeroA A
            else cAxGSwA A a (addA A st.mem.d (fstC A (sndC A (sndC A code)))) (addA A st.mem.h
              (fstC A (sndC A code)))) = mem_ax.t := by
          dsimp only [mem_ax, stepCommand, axOutput, arithmeticOperations, Option.getD_some]
          by_cases hah : a = addA A st.mem.h (fstC A (sndC A code)) <;> simp [had, hah]
        have hmd : mem_ax.d = zeroA A := rfl
        have hmh : mem_ax.h = zeroA A := rfl
        have h174' : SubExecA A registerNode_164
            (ZF171.VM.registers np' st.mem.t st.mem.w a st.mem.d st.mem.h (zeroA A) (zeroA A) (sndC A code))
              (.brk 1)
            (ZF171.VM.registers np' mem_ax.t mem_ax.w (zeroA A) mem_ax.d mem_ax.h (zeroA A)
              (zeroA A) rest) := by
          have hex :
            (if a = addA A st.mem.d (fstC A (sndC A (sndC A code))) then (ProgramTree.Exit.norm : ProgramTree.Exit)
              else .brk 1) = .brk 1 := ite_eq_right had
          rw [← ht_eq, hmd, hmh, ← hex]; exact h174
        have h175 : SubExecA A registerNode_165
            (ZF171.VM.registers np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) (.brk 1)
            (ZF171.VM.registers np' mem_ax.t mem_ax.w (zeroA A) mem_ax.d mem_ax.h (zeroA A)
              (zeroA A) rest) :=
          subExecA_nodeSeqBrk hPA (by decide) hdec3b h174'
        have h179 : SubExecA A registerNode_169
            (ZF171.VM.registers np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) .norm
            (ZF171.VM.registers np' mem_ax.t mem_ax.w (zeroA A) mem_ax.d mem_ax.h (zeroA A)
              (zeroA A) rest) :=
          subExecA_nodeLeftBrk1 h175
        have h180 : SubExecA A registerNode_171
            (ZF171.VM.registers np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) (.cont 2)
            (ZF171.VM.registers np' mem_ax.t mem_ax.w (zeroA A) mem_ax.d mem_ax.h (zeroA A)
              (zeroA A) rest) :=
          subExecA_nodeSeqContEsc hPA h179 (subExecA_continueTo hPA 3 _)
        have h181 : SubExecA A registerNode_172
            (ZF171.VM.registers np' st.mem.t st.mem.w (succA A (succA A a)) st.mem.d st.mem.h (zeroA A)
              (zeroA A) (sndC A code)) (.cont 1)
            (ZF171.VM.registers np' mem_ax.t mem_ax.w (zeroA A) mem_ax.d mem_ax.h (zeroA A)
              (zeroA A) rest) :=
          subExecA_nodeSeqContEsc hPA hdec3a h180
        rcases h181 [true, false, true,
          false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont with
          ⟨l181, a181, b181, hr181⟩
        rcases arithRMReaches_trans hPA _ hr50_a hr181 with ⟨aa, bb, hra⟩
        have hax : stepEnumerator (arithmeticOperations A) ⟨[]⟩ st = some ⟨np', rest, mem_ax⟩ := by
          change Option.map (fun res : A × Memory A => (⟨np', res.1, res.2⟩ : EnumeratorState A))
            (stepWord (arithmeticOperations A) ⟨[]⟩ code st.mem) = _
          simp only [stepWord, hdec, stepCommand, Option.map_some, parsedOutput, arithmeticOperations]
          simp [mem_ax, stepCommand, axOutput, rest, had]
        rw [hax]
        exact ⟨_, aa, bb, hra⟩

omit hPA in
theorem arithRecordCanonicalState_eq_storeToRegsA :
    arithRecordCanonicalState A =
      ⟨(⟨21, by decide⟩ : Fin registerDAG.size).cast registerDAG_size,
        storeToRegsA A (initialState (arithmeticOperations A))⟩ := by
  unfold arithRecordCanonicalState ArithRMState.ofNat
  congr 1
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

private theorem subReaches22_iff (st₁ st₂ : EnumeratorState A) :
    SubReachesRegsA A ⟨21, by decide⟩ ⟨21, by decide⟩
      (storeToRegsA A st₁) (storeToRegsA A st₂) ↔
      ∃ len a b : A, ArithRMReaches A (nativeLogicalRegisterProgram) len a b
        ⟨⟨21, by decide⟩, storeToRegsA A st₁⟩ ⟨⟨21, by decide⟩, storeToRegsA A st₂⟩ :=
  subReachesRegsA_iff hPA

set_option maxHeartbeats 600000 in
-- large proof term elaboration
theorem arithRMHalts_of_cEnumHaltsA (hc : OpenTuring.Calculus.CGB2.BeforeAX.Internal.Halts (A := A) ⟨[]⟩) :
    ArithRMHalts A nativeLogicalRegisterProgram (arithRecordCanonicalState A) := by
  rcases hc with ⟨k, a, b, stₖ, ⟨h0, hsteps, hk⟩, hnone⟩
  have hP : Definable1 A (fun i => leA A i k →
      SubReachesRegsA A ⟨21, by decide⟩ ⟨21, by decide⟩
        (storeToRegsA A (initialState (arithmeticOperations A))) (storeToRegsA A (decodeEnumeratorState A (betaA A a b i)))) := by
    have hfi : DefinableFun1 A (fun i => i) := DefinableFun1.id
    have hle : Definable1 A (fun i => leA A i k) :=
      Definable1.le_funs hfi (DefinableFun1.const k)
    let fbi : A → A := fun i => betaA A a b i
    let fnp : A → A := fun i => cFstA A (fbi i)
    let fpl : A → A := fun i => cFstA A (cSndA A (fbi i))
    let fm : A → A := fun i => cSndA A (cSndA A (fbi i))
    let ft : A → A := fun i => cFstA A (fm i)
    let fw : A → A := fun i => cFstA A (cSndA A (fm i))
    let fd : A → A := fun i => cFstA A (cSndA A (cSndA A (fm i)))
    let fh : A → A := fun i => cSndA A (cSndA A (cSndA A (fm i)))
    have hbi : DefinableFun1 A fbi := DefinableFun1.beta hPA a b
    have hnp : DefinableFun1 A fnp := (pa_definableFun1_cFst hPA).comp hbi
    have hpl : DefinableFun1 A fpl :=
      (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp hbi)
    have hm : DefinableFun1 A fm :=
      (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp hbi)
    have ht : DefinableFun1 A ft := (pa_definableFun1_cFst hPA).comp hm
    have hw : DefinableFun1 A fw :=
      (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp hm)
    have hd : DefinableFun1 A fd :=
      (pa_definableFun1_cFst hPA).comp
        ((pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp hm))
    have hh : DefinableFun1 A fh :=
      (pa_definableFun1_cSnd hPA).comp
        ((pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp hm))
    have hst_code : DefinableFun1 A (fun i =>
        cPairA A (ofNatA A 21) (packFinA A (storeToRegsA A (decodeEnumeratorState A (betaA A a b i))))) :=
          by
      have heq : (fun i => cPairA A (ofNatA A 21)
            (packFinA A (storeToRegsA A (decodeEnumeratorState A (betaA A a b i))))) =
          (fun i => cPairA A (ofNatA A 21) (mkRegsCodeA A (fnp i) (ft i) (fw i) (zeroA A)
            (fd i) (fh i) (zeroA A) (zeroA A) (fpl i))) := by
        funext i
        dsimp only [storeToRegsA, decodeEnumeratorState, decodeMemory, fnp, ft, fw, fd, hh, fm, fpl, fbi]
        rw [packFinA_mkRegsA]
      rw [heq]
      exact DefinableFun1.app2 (pa_definableFun2_cPair hPA) (DefinableFun1.const _)
        (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hnp (DefinableFun1.app2 (pa_definableFun2_cPair hPA) ht
          (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hw (DefinableFun1.app2 (pa_definableFun2_cPair hPA)
            (DefinableFun1.const (zeroA A)) (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hd
              (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hh (DefinableFun1.app2 (pa_definableFun2_cPair hPA)
                (DefinableFun1.const (zeroA A)) (DefinableFun1.app2 (pa_definableFun2_cPair hPA)
                  (DefinableFun1.const (zeroA A)) (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hpl
                    (DefinableFun1.const (zeroA A)))))))))))
    exact hle.imp (Definable1.comp2 (pa_definable2_arithRMReachesExists hPA
      (nativeLogicalRegisterProgram))
      (DefinableFun1.const _) hst_code)
  have hreach_k : SubReachesRegsA A ⟨21, by decide⟩ ⟨21, by decide⟩
      (storeToRegsA A (initialState (arithmeticOperations A))) (storeToRegsA A stₖ) := by
    have hind := (Definable1.induction hPA hP ?_ ?_) k (pa_le_refl hPA k)
    · simpa only [hk, pa_decodeEnumeratorState_encode hPA] using hind
    · intro _
      rw [h0, pa_decodeEnumeratorState_encode hPA]
      rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A)
          (encodeRMStateA A (⟨(⟨21, by decide⟩ : Fin registerDAG.size),
            storeToRegsA A (initialState (arithmeticOperations A))⟩ :
            ArithRMState A registerCount registerDAG.size)) with ⟨a₀, b₀, _, h0'⟩
      exact (subReaches22_iff hPA (initialState (arithmeticOperations A)) (initialState (arithmeticOperations A))).mpr
        ⟨zeroA A, a₀, b₀, h0', (fun i hi => absurd hi (pa_not_lt_zero hPA i)), h0'⟩
    · intro m ih hm_le
      have hm_lt : ltA A m k := by
        rcases hm_le with ⟨d, hd⟩
        exact ⟨d, by rw [(basicLaws_of_model hPA).add_succ, ← pa_succ_add hPA, hd]⟩
      have hm_le' : leA A m k := by
        rcases hm_le with ⟨d, hd⟩
        exact ⟨succA A d, by rw [(basicLaws_of_model hPA).add_succ, ← pa_succ_add hPA, hd]⟩
      rcases (subReaches22_iff hPA (initialState (arithmeticOperations A)) (decodeEnumeratorState A (betaA A a b m))).mp
          (ih hm_le') with ⟨l1, a1, b1, hr1⟩
      have hstep := hsteps m hm_lt
      have hsim := cEnumStep_sim_recordProgA hPA (decodeEnumeratorState A (betaA A a b m))
      have hce : stepEnumerator (arithmeticOperations A) ⟨[]⟩ (decodeEnumeratorState A (betaA A a b m)) =
          some (decodeEnumeratorState A (betaA A a b (succA A m))) := by
        simpa only [StepCode, pa_decodeEnumeratorState_encode hPA] using hstep
      rw [hce] at hsim
      rcases hsim with ⟨l2, a2, b2, hr2⟩
      rcases arithRMReaches_trans hPA _ hr1 hr2 with ⟨aa, bb, hra⟩
      exact (subReaches22_iff hPA (initialState (arithmeticOperations A)) (decodeEnumeratorState A (betaA A a b (succA A m)))).mpr
        ⟨addA A l1 l2, aa, bb, hra⟩
  rcases (subReaches22_iff hPA (initialState (arithmeticOperations A)) stₖ).mp hreach_k with ⟨l_all, a_all, b_all, hr_all⟩
  have hsim_none := cEnumStep_sim_recordProgA hPA stₖ
  rw [hnone] at hsim_none
  rcases hsim_none with ⟨l_end, a_end, b_end, sk, hr_end, hhalt⟩
  rcases arithRMReaches_trans hPA _ hr_all hr_end with ⟨aa, bb, hfin⟩
  have htree_halts : ArithRMHalts A (nativeLogicalRegisterProgram)
      ⟨⟨21, by decide⟩, storeToRegsA A (initialState (arithmeticOperations A))⟩ :=
    ⟨addA A l_all l_end, aa, bb, sk, hfin, hhalt⟩
  rw [arithRecordCanonicalState_eq_storeToRegsA]
  exact htree_halts

set_option maxHeartbeats 400000 in
-- large proof term elaboration
/-- **End-to-End Arithmetic Proof-to-Halting Theorem (`CInconsistentA A → A ⊨ sigma1Halts
recordMachine`)**
for any first-order model `A ⊨ PA`. -/
theorem sigma1Halts_of_cInconsistentA (hinc : CInconsistentA A) :
    A ⊨ sigma1Halts candidate :=
  zf171_sigma1Halts_of_rmHalts hPA
    (arithRMHalts_of_cEnumHaltsA hPA (halts_of_cProof hPA (Reset.empty hPA) hinc))

end

end ZF171.Internal
