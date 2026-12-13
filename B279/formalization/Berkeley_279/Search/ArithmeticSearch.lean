/- Adapted from Cryptids Zf173 CEnumSimArith at the pinned vendor revision.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see the vendor licenses.
-/
module
public import Berkeley_279.Search.ArithmeticAx
public import Berkeley_279.Search.ArithmeticEmitter
public import Berkeley_279.Search.Simulation

@[expose] public section
open OpenTuring.Calculus.CGB2
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Berkeley_279.Search.ArithmeticTree
open OpenTuring.FirstOrder
open OpenTuring.Calculus.CGB2
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.RegisterMachine (ProgramTree DAGPrim)
open OpenTuring.RegisterMachine.ModelReachability
open OpenTuring.RegisterMachine.ModelTree
open OpenTuring.Arithmetic.Model
open Berkeley_279.Search.TreeData

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA
open OpenTuring.Calculus.CGB2.BeforeAX.Internal

open Classical in
theorem modifiedAX_runsA (np t w a d h pl : A) :
    let E := Source.extraAxiomsA (A := A)
    let p1 := unpairC A pl
    let p2 := unpairC A p1.2
    let d2 := addA A d p2.1
    let h2 := addA A h p1.1
    let m := ((stepCommand (arithmeticOperations A)) E (.ax a p2.1 p1.1) ⟨t,w,d,h⟩).getD
      ⟨zeroA A, zeroA A, zeroA A, zeroA A⟩
    SubExecA registerDAG (fun _ => .halt) A Berkeley_279.Search.modifiedAX
      (registers np t w a d h (zeroA A) (zeroA A) pl)
      (if a = d2 then .norm else .brk 1)
      (registers np (if a = h2 then zeroA A else cAxGSwA A a d2 h2) m.w
        (zeroA A) (zeroA A) (zeroA A) (zeroA A) (zeroA A) p2.2) := by
  intro E p1 p2 d2 h2 m
  have prefixRun := Emitter.prefix_runsA hPA np t w a d h pl
  have standard := dagNd_164_runsA hPA np (E.prepend (pairC A) t w).1
    (E.prepend (pairC A) t w).2 a d h pl
  change SubExecA registerDAG (fun _ => .halt) A (.node 7212 Emitter.tree registerNode_164) _ _ _
  by_cases matchingDepth : a = d2
  · rw [ite_eq_left matchingDepth]
    dsimp only at standard
    rw [ite_eq_left matchingDepth] at standard
    exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA prefixRun standard
  · rw [ite_eq_right matchingDepth]
    dsimp only at standard
    rw [ite_eq_right matchingDepth] at standard
    exact subExecA_nodeSeqBrk (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (by decide) prefixRun standard


open Classical in
theorem enumStep_sim_registerProgram (st : EnumeratorState A) :
    match (stepEnumerator (arithmeticOperations A)) Source.extraAxiomsA st with
    | none =>
      ArithRMHalts A (registerProgram) ⟨⟨21, by decide⟩, storeToRegsA A st⟩
    | some st' =>
      ∃ len a b : A,
        ArithRMReaches A (registerProgram) len a b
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
      some ⟨7324, by decide⟩ := by decide +kernel
  have htgt_181_cont : ProgramTree.exitTarget registerDAG [true, false, true, false] (.cont 1) =
      some ⟨21, by decide⟩ := by decide
  have hsub_182 : ProgramTree.subtree registerDAG [true, false, true, true] = some registerNode_173 := rfl
  have hloc_182 : registerDAG.locate [true, false, true, true] 0 = some 7324 := rfl
  have htgt_182_norm : ProgramTree.exitTarget registerDAG [true, false, true, true] .norm =
      some ⟨7331, by decide⟩ := by decide +kernel
  have hsub_36 : ProgramTree.subtree registerDAG [true, true] = some registerNode_21 := rfl
  have hloc_36 : registerDAG.locate [true, true] 0 = some 7331 := rfl
  have htgt_36_cont : ProgramTree.exitTarget registerDAG [true, true] (.cont 2) =
      some ⟨0, by decide⟩ := by decide +kernel
  set code := if st.pl = zeroA A then pairC A (zeroA A) st.np else subA A st.pl (ofNatA A 1)
  set np' := if st.pl = zeroA A then succA A st.np else st.np
  have h50 := dagNd_49_runsA hPA st.np st.mem.t st.mem.w st.mem.d st.mem.h st.pl
  rcases h50 [true, false, false] ⟨21, by decide⟩ hsub_50 hloc_50 ⟨38, by decide⟩ htgt_50 with
    ⟨l50, a50, b50, hr50⟩
  rcases pa_cases hPA (fstC A code) with hc0 | ⟨k, hck⟩
  · have hr50_0 : ArithRMReaches A (registerProgram) l50 a50 b50
        ⟨⟨21, by decide⟩, storeToRegsA A st⟩
        ⟨⟨38, by decide⟩, registers np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h
          (zeroA A) (zeroA A) (sndC A code)⟩ := by
      rw [hc0] at hr50; exact hr50
    have hdec3 : SubExecA registerDAG (fun _ => .halt) A registerNode_50
        (registers np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
          (sndC A code))
        (.brk 1)
        (registers np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
          (sndC A code)) :=
      subExecA_decZero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA ⟨3, by decide⟩ rfl
    have h181 : SubExecA registerDAG (fun _ => .halt) A registerNode_172
        (registers np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
          (sndC A code))
        .norm
        (registers np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
          (sndC A code)) :=
      subExecA_nodeLeftBrk1 (root := registerDAG) hdec3
    rcases h181 [true, false, true,
      false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨7324, by decide⟩ htgt_181_norm with
      ⟨l181, a181, b181, hr181⟩
    have h182 := dagNd_173_runsA hPA np' st.mem.t st.mem.w st.mem.d st.mem.h (sndC A code)
    rcases h182 [true, false, true,
      true] ⟨7324, by decide⟩ hsub_182 hloc_182 ⟨7331, by decide⟩ htgt_182_norm with
      ⟨l182, a182, b182, hr182⟩
    have h36 : SubExecA registerDAG (fun _ => .halt) A registerNode_21
        (registers np' st.mem.h st.mem.w (zeroA A) st.mem.d (addA A st.mem.t st.mem.h)
          (zeroA A) (zeroA A) (sndC A code))
        (.cont 2)
        (registers np' st.mem.h st.mem.w (zeroA A) st.mem.d (addA A st.mem.t st.mem.h)
          (ofNatA A 1) (zeroA A) (sndC A code)) := by
      dsimp only [Berkeley_279.Search.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨np', st.mem.h, st.mem.w, (zeroA A), st.mem.d, (addA A st.mem.t st.mem.h), (zeroA A), (zeroA A), (sndC A code)⟩ (ofNatA A 1))]
      exact subExecA_incContinue (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA ⟨6, by decide⟩ 2 _
    rcases h36 [true, true] ⟨7331, by decide⟩ hsub_36 hloc_36 ⟨0, by decide⟩ htgt_36_cont with
      ⟨l36, a36, b36, hr36⟩
    rcases OpenTuring.Arithmetic.BetaTraces.trans hPA hr50_0 hr181 with ⟨aa1, bb1, hra1⟩
    rcases OpenTuring.Arithmetic.BetaTraces.trans hPA hra1 hr182 with ⟨aa2, bb2, hra2⟩
    rcases OpenTuring.Arithmetic.BetaTraces.trans hPA hra2 hr36 with ⟨aa3, bb3, hra3⟩
    have h31 := dagNd_30_runsA hPA np' st.mem.h st.mem.w (zeroA A) st.mem.d
      (addA A st.mem.t st.mem.h) (ofNatA A 1) (sndC A code)
    by_cases hsum : addA A st.mem.t st.mem.h = ofNatA A 1
    · have hcstep : (stepEnumerator (arithmeticOperations A)) Source.extraAxiomsA st = none := by
        have hdec : (decodeStep (arithmeticOperations A)) code = (.shift, sndC A code) := by
          unfold decodeStep; rw [ite_eq_left hc0]
        change ((stepWord (arithmeticOperations A)) Source.extraAxiomsA code st.mem).map (fun p => (⟨np', p.1, p.2⟩ : EnumeratorState A)) = _
        unfold stepWord
        rw [hdec]
        simp [stepCommand, shiftMemory, axOutput, stepCommand, shiftMemory, axOutput, hsum]
      rw [hcstep]
      rcases h31.1 hsum [false] ⟨0, by decide⟩ hsub_31 hloc_31 with ⟨l31, a31, b31, sk, hr31, hhalt⟩
      rcases OpenTuring.Arithmetic.BetaTraces.trans hPA hra3 hr31 with ⟨aa4, bb4, hra4⟩
      exact ⟨_, aa4, bb4, sk, hra4, hhalt⟩
    · have hcstep : (stepEnumerator (arithmeticOperations A)) Source.extraAxiomsA st = some ⟨np', sndC A code,
          ⟨st.mem.h, sndC A st.mem.w, st.mem.d, fstC A st.mem.w⟩⟩ := by
        have hdec : (decodeStep (arithmeticOperations A)) code = (.shift, sndC A code) := by
          unfold decodeStep; rw [ite_eq_left hc0]
        change ((stepWord (arithmeticOperations A)) Source.extraAxiomsA code st.mem).map (fun p => (⟨np', p.1, p.2⟩ : EnumeratorState A)) = _
        unfold stepWord
        rw [hdec]
        simp [stepCommand, shiftMemory, axOutput, parsedOutput, stepCommand, shiftMemory, axOutput, hsum]
      rw [hcstep]
      rcases h31.2 hsum [false] ⟨0, by decide⟩ hsub_31 hloc_31 ⟨21, by decide⟩ htgt_31 with
        ⟨l31, a31, b31, hr31⟩
      rcases OpenTuring.Arithmetic.BetaTraces.trans hPA hra3 hr31 with ⟨aa4, bb4, hra4⟩
      exact ⟨_, aa4, bb4, hra4⟩
  · rcases pa_cases hPA k with rfl | ⟨a, rfl⟩
    · have hfc1 : fstC A code = ofNatA A 1 := hck
      have hr50_1 : ArithRMReaches A (registerProgram) l50 a50 b50
          ⟨⟨21, by decide⟩, storeToRegsA A st⟩
          ⟨⟨38, by decide⟩, registers np' st.mem.t st.mem.w (ofNatA A 1) st.mem.d st.mem.h
            (zeroA A) (zeroA A) (sndC A code)⟩ := by
        rw [hfc1] at hr50; exact hr50
      have hdec3a : SubExecA registerDAG (fun _ => .halt) A registerNode_50
          (registers np' st.mem.t st.mem.w (ofNatA A 1) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code))
          .norm
          (registers np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code)) := by
        dsimp only [Berkeley_279.Search.registers]
        rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .parameter ⟨np', st.mem.t, st.mem.w, (ofNatA A 1), st.mem.d, st.mem.h, (zeroA A), (zeroA A), (sndC A code)⟩ (zeroA A))]
        exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
      have h175 : SubExecA registerDAG (fun _ => .halt) A registerNode_165
          (registers np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code))
          .norm
          (registers np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code)) :=
        subExecA_nodeLeftBrk1 (root := registerDAG) (subExecA_decZero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA ⟨3, by decide⟩ rfl)
      set mem_mp := ((stepCommand (arithmeticOperations A) ⟨[]⟩) (.mp (fstC A (sndC A code))) st.mem).getD
        ⟨zeroA A, zeroA A, zeroA A, zeroA A⟩
      have h178 := dagNd_168_runsA hPA np' st.mem.t st.mem.w st.mem.d st.mem.h (sndC A code)
      have h179 : SubExecA registerDAG (fun _ => .halt) A registerNode_169
          (registers np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code))
          .norm
          (registers np' mem_mp.t mem_mp.w (zeroA A) mem_mp.d mem_mp.h (zeroA A) (zeroA A)
            (sndC A (sndC A code))) :=
        subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h175 h178
      have h180 : SubExecA registerDAG (fun _ => .halt) A registerNode_171
          (registers np' st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code))
          (.cont 2)
          (registers np' mem_mp.t mem_mp.w (zeroA A) mem_mp.d mem_mp.h (zeroA A) (zeroA A)
            (sndC A (sndC A code))) :=
        subExecA_nodeSeqContEsc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h179 (subExecA_continueTo (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA 3 _)
      have h181 : SubExecA registerDAG (fun _ => .halt) A registerNode_172
          (registers np' st.mem.t st.mem.w (ofNatA A 1) st.mem.d st.mem.h (zeroA A) (zeroA A)
            (sndC A code))
          (.cont 1)
          (registers np' mem_mp.t mem_mp.w (zeroA A) mem_mp.d mem_mp.h (zeroA A) (zeroA A)
            (sndC A (sndC A code))) :=
        subExecA_nodeSeqContEsc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA hdec3a h180
      rcases h181 [true, false, true,
        false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont with
        ⟨l181, a181, b181, hr181⟩
      rcases OpenTuring.Arithmetic.BetaTraces.trans hPA hr50_1 hr181 with ⟨aa, bb, hra⟩
      have hmp : (stepEnumerator (arithmeticOperations A)) Source.extraAxiomsA st = some ⟨np', sndC A (sndC A code), mem_mp⟩ := by
        have hdec : (decodeStep (arithmeticOperations A)) code = (.mp (fstC A (sndC A code)), sndC A (sndC A code)) := by
          have hfc0 : fstC A code ≠ zeroA A := by
            rw [hfc1]; exact (basicLaws_of_model hPA).succ_ne_zero (zeroA A)
          unfold decodeStep
          rw [ite_eq_right hfc0, ite_eq_left hfc1]
        change ((stepWord (arithmeticOperations A)) Source.extraAxiomsA code st.mem).map (fun p => (⟨np', p.1, p.2⟩ : EnumeratorState A)) = _
        unfold stepWord
        rw [hdec]
        simp only [stepCommand, shiftMemory, axOutput, mem_mp, stepCommand, shiftMemory, axOutput]
        split_ifs <;> rfl
      rw [hmp]
      exact ⟨_, aa, bb, hra⟩
    · have ha_sub : subA A (fstC A code) (ofNatA A 2) = a := by
        apply pa_sub_eq_of_add_eq hPA
        rw [hck, show ofNatA A 2 = succA A (ofNatA A 1) from rfl, pa_succ_add hPA,
          show ofNatA A 1 = succA A (zeroA A) from rfl, pa_succ_add hPA, pa_zero_add hPA]
      have hr50_a : ArithRMReaches A (registerProgram) l50 a50 b50
          ⟨⟨21, by decide⟩, storeToRegsA A st⟩
          ⟨⟨38, by decide⟩, registers np' st.mem.t st.mem.w (succA A (succA A a)) st.mem.d st.mem.h
            (zeroA A) (zeroA A) (sndC A code)⟩ := by
        rw [hck] at hr50; exact hr50
      have hdec3a : SubExecA registerDAG (fun _ => .halt) A registerNode_50
          (registers np' st.mem.t st.mem.w (succA A (succA A a)) st.mem.d st.mem.h
            (zeroA A) (zeroA A) (sndC A code))
          .norm
          (registers np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h
            (zeroA A) (zeroA A) (sndC A code)) := by
        dsimp only [Berkeley_279.Search.registers]
        rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .parameter ⟨np', st.mem.t, st.mem.w, (succA A (succA A a)), st.mem.d, st.mem.h, (zeroA A), (zeroA A), (sndC A code)⟩ (succA A a))]
        exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
      have hdec3b : SubExecA registerDAG (fun _ => .halt) A registerNode_50
          (registers np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h
            (zeroA A) (zeroA A) (sndC A code))
          .norm
          (registers np' st.mem.t st.mem.w a st.mem.d st.mem.h
            (zeroA A) (zeroA A) (sndC A code)) := by
        dsimp only [Berkeley_279.Search.registers]
        rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .parameter ⟨np', st.mem.t, st.mem.w, (succA A a), st.mem.d, st.mem.h, (zeroA A), (zeroA A), (sndC A code)⟩ a)]
        exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
      set mem_ax :=
        ((stepCommand (arithmeticOperations A)) Source.extraAxiomsA (.ax a (fstC A (sndC A (sndC A code))) (fstC A (sndC A code))) st.mem).getD
        ⟨zeroA A, zeroA A, zeroA A, zeroA A⟩
      set rest := sndC A (sndC A (sndC A code))
      have hne0 : fstC A code ≠ zeroA A := by rw [hck]; exact (basicLaws_of_model hPA).succ_ne_zero _
      have hne1 : fstC A code ≠ ofNatA A 1 := by
        intro heq1
        rw [hck, show ofNatA A 1 = succA A (zeroA A) from rfl] at heq1
        exact (basicLaws_of_model hPA).succ_ne_zero a ((basicLaws_of_model hPA).succ_inj heq1)
      have hdec :
        (decodeStep (arithmeticOperations A)) code = (.ax a (fstC A (sndC A (sndC A code))) (fstC A (sndC A code)),
        rest) := by
        dsimp only [decodeStep, arithmeticOperations]
        rw [ite_eq_right hne0, ite_eq_right hne1, ha_sub]
      have h174 := modifiedAX_runsA hPA np' st.mem.t st.mem.w a st.mem.d st.mem.h (sndC A code)
      by_cases had : a = addA A st.mem.d (fstC A (sndC A (sndC A code)))
      · set t_mid := if a = addA A st.mem.h (fstC A (sndC A code)) then zeroA A
          else
            cAxGSwA A a (addA A st.mem.d (fstC A (sndC A (sndC A code)))) (addA A st.mem.h
            (fstC A (sndC A code)))
        have h174' : SubExecA registerDAG (fun _ => .halt) A Berkeley_279.Search.modifiedAX
            (registers np' st.mem.t st.mem.w a st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) .norm
            (registers np' t_mid mem_ax.w (zeroA A) (zeroA A) (zeroA A) (zeroA A) (zeroA A) rest) :=
              by
          have hex :
            (if a = addA A st.mem.d (fstC A (sndC A (sndC A code))) then (ProgramTree.Exit.norm : ProgramTree.Exit)
              else .brk 1) = .norm := ite_eq_left had
          rw [← hex]; exact h174
        have h165 : SubExecA registerDAG (fun _ => .halt) A registerNode_165
            (registers np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) .norm
            (registers np' t_mid mem_ax.w (zeroA A) (zeroA A) (zeroA A) (zeroA A) (zeroA A) rest) :=
          subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA hdec3b h174'
        have hmp_ne : ∀ v : A, zeroA A ≠ cISwA A t_mid v := by
          intro v heq
          unfold cISwA at heq
          rw [show ofNatA A 4 = succA A (ofNatA A 3) from rfl, (basicLaws_of_model hPA).add_succ] at heq
          exact (basicLaws_of_model hPA).succ_ne_zero _ heq.symm
        have h168_raw := dagNd_168_runsA hPA np' t_mid mem_ax.w (zeroA A) (zeroA A) rest
        have h168 : SubExecA registerDAG (fun _ => .halt) A registerNode_168
            (registers np' t_mid mem_ax.w (zeroA A) (zeroA A) (zeroA A) (zeroA A)
              (zeroA A) rest) .norm
            (registers np' (zeroA A) mem_ax.w (zeroA A) (fstC A rest) (zeroA A) (zeroA A) (zeroA A)
              (sndC A rest)) := by
          simpa [stepCommand, shiftMemory, axOutput, hmp_ne, pa_zero_add hPA, unpairC, fstC, sndC] using h168_raw
        have h179 : SubExecA registerDAG (fun _ => .halt) A registerNode_169
            (registers np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) .norm
            (registers np' (zeroA A) mem_ax.w (zeroA A) (fstC A rest) (zeroA A) (zeroA A) (zeroA A)
              (sndC A rest)) :=
          subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h165 h168
        have h180 : SubExecA registerDAG (fun _ => .halt) A registerNode_171
            (registers np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) (.cont 2)
            (registers np' (zeroA A) mem_ax.w (zeroA A) (fstC A rest) (zeroA A) (zeroA A) (zeroA A)
              (sndC A rest)) :=
          subExecA_nodeSeqContEsc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h179 (subExecA_continueTo (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA 3 _)
        have h181 : SubExecA registerDAG (fun _ => .halt) A registerNode_172
            (registers np' st.mem.t st.mem.w (succA A (succA A a)) st.mem.d st.mem.h (zeroA A)
              (zeroA A) (sndC A code)) (.cont 1)
            (registers np' (zeroA A) mem_ax.w (zeroA A) (fstC A rest) (zeroA A) (zeroA A) (zeroA A)
              (sndC A rest)) :=
          subExecA_nodeSeqContEsc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA hdec3a h180
        rcases h181 [true, false, true,
          false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont with
          ⟨l181, a181, b181, hr181⟩
        rcases OpenTuring.Arithmetic.BetaTraces.trans hPA hr50_a hr181 with ⟨aa, bb, hra⟩
        have hax : (stepEnumerator (arithmeticOperations A)) Source.extraAxiomsA st = some ⟨np', sndC A rest, ⟨zeroA A, mem_ax.w, fstC A rest,
          zeroA A⟩⟩ := by
          change ((stepWord (arithmeticOperations A)) Source.extraAxiomsA code st.mem).map (fun p => (⟨np', p.1, p.2⟩ : EnumeratorState A)) = _
          unfold stepWord
          rw [hdec]
          simp only [stepCommand, shiftMemory, axOutput, parsedOutput, mem_ax, stepCommand, shiftMemory, axOutput, prepare, Option.map_some, Option.getD_some, ite_eq_left had]
        rw [hax]
        exact ⟨_, aa, bb, hra⟩
      · have ht_eq : (if a = addA A st.mem.h (fstC A (sndC A code)) then zeroA A
            else cAxGSwA A a (addA A st.mem.d (fstC A (sndC A (sndC A code)))) (addA A st.mem.h
              (fstC A (sndC A code)))) = mem_ax.t := by
          dsimp only [mem_ax, stepCommand, shiftMemory, axOutput, prepare, stepCommand, shiftMemory, axOutput, Option.getD_some]
          by_cases hah : a = addA A st.mem.h (fstC A (sndC A code)) <;> simp [had, hah]
        have hmd : mem_ax.d = zeroA A := rfl
        have hmh : mem_ax.h = zeroA A := rfl
        have h174' : SubExecA registerDAG (fun _ => .halt) A Berkeley_279.Search.modifiedAX
            (registers np' st.mem.t st.mem.w a st.mem.d st.mem.h (zeroA A) (zeroA A) (sndC A code))
              (.brk 1)
            (registers np' mem_ax.t mem_ax.w (zeroA A) mem_ax.d mem_ax.h (zeroA A)
              (zeroA A) rest) := by
          have hex :
            (if a = addA A st.mem.d (fstC A (sndC A (sndC A code))) then (ProgramTree.Exit.norm : ProgramTree.Exit)
              else .brk 1) = .brk 1 := ite_eq_right had
          rw [← ht_eq, hmd, hmh, ← hex]; exact h174
        have h175 : SubExecA registerDAG (fun _ => .halt) A registerNode_165
            (registers np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) (.brk 1)
            (registers np' mem_ax.t mem_ax.w (zeroA A) mem_ax.d mem_ax.h (zeroA A)
              (zeroA A) rest) :=
          subExecA_nodeSeqBrk (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (by decide) hdec3b h174'
        have h179 : SubExecA registerDAG (fun _ => .halt) A registerNode_169
            (registers np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) .norm
            (registers np' mem_ax.t mem_ax.w (zeroA A) mem_ax.d mem_ax.h (zeroA A)
              (zeroA A) rest) :=
          subExecA_nodeLeftBrk1 (root := registerDAG) h175
        have h180 : SubExecA registerDAG (fun _ => .halt) A registerNode_171
            (registers np' st.mem.t st.mem.w (succA A a) st.mem.d st.mem.h (zeroA A) (zeroA A)
              (sndC A code)) (.cont 2)
            (registers np' mem_ax.t mem_ax.w (zeroA A) mem_ax.d mem_ax.h (zeroA A)
              (zeroA A) rest) :=
          subExecA_nodeSeqContEsc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h179 (subExecA_continueTo (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA 3 _)
        have h181 : SubExecA registerDAG (fun _ => .halt) A registerNode_172
            (registers np' st.mem.t st.mem.w (succA A (succA A a)) st.mem.d st.mem.h (zeroA A)
              (zeroA A) (sndC A code)) (.cont 1)
            (registers np' mem_ax.t mem_ax.w (zeroA A) mem_ax.d mem_ax.h (zeroA A)
              (zeroA A) rest) :=
          subExecA_nodeSeqContEsc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA hdec3a h180
        rcases h181 [true, false, true,
          false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont with
          ⟨l181, a181, b181, hr181⟩
        rcases OpenTuring.Arithmetic.BetaTraces.trans hPA hr50_a hr181 with ⟨aa, bb, hra⟩
        have hax : (stepEnumerator (arithmeticOperations A)) Source.extraAxiomsA st = some ⟨np', rest, mem_ax⟩ := by
          change ((stepWord (arithmeticOperations A)) Source.extraAxiomsA code st.mem).map (fun p => (⟨np', p.1, p.2⟩ : EnumeratorState A)) = _
          unfold stepWord
          rw [hdec]
          simp only [stepCommand, shiftMemory, axOutput, parsedOutput, mem_ax, stepCommand, shiftMemory, axOutput, prepare, Option.map_some, Option.getD_some, ite_eq_right had]
        rw [hax]
        exact ⟨_, aa, bb, hra⟩

theorem subReaches22_iff (st₁ st₂ : EnumeratorState A) :
    SubReachesRegsA A ⟨21, by decide⟩ ⟨21, by decide⟩
      (storeToRegsA A st₁) (storeToRegsA A st₂) ↔
      ∃ len a b : A, ArithRMReaches A (registerProgram) len a b
        ⟨⟨21, by decide⟩, storeToRegsA A st₁⟩ ⟨⟨21, by decide⟩, storeToRegsA A st₂⟩ :=
  subReachesRegsA_iff hPA

set_option maxHeartbeats 600000 in
-- large proof term elaboration
/-- Every internal halting proof-search trace gives a halting trace of the exact normalized register program. -/
theorem arithRMHalts_of_halting (hc : Halts (Source.extraAxiomsA (A := A))) :
    ArithRMHalts A registerProgram ⟨⟨21, by decide⟩, storeToRegsA A ((initialState (arithmeticOperations A)))⟩ := by
  rcases hc with ⟨k, a, b, stₖ, ⟨h0, hsteps, hk⟩, hnone⟩
  have hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun i => leA A i k →
      SubReachesRegsA A ⟨21, by decide⟩ ⟨21, by decide⟩
        (storeToRegsA A ((initialState (arithmeticOperations A)))) (storeToRegsA A (decodeEnumeratorState A (betaA A a b i))))) (arguments 0)) := by
    have hfi : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fun i => i) (arguments 0)) := (FiniteDefinableFunction.proj 0)
    have hle : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => (fun i => leA A i k) (arguments 0)) :=
      (FiniteDefinable.app₂ definable_le hfi (FiniteDefinableFunction.const k))
    let fbi : A → A := fun i => betaA A a b i
    let fnp : A → A := fun i => cFstA A (fbi i)
    let fpl : A → A := fun i => cFstA A (cSndA A (fbi i))
    let fm : A → A := fun i => cSndA A (cSndA A (fbi i))
    let ft : A → A := fun i => cFstA A (fm i)
    let fw : A → A := fun i => cFstA A (cSndA A (fm i))
    let fd : A → A := fun i => cFstA A (cSndA A (cSndA A (fm i)))
    let fh : A → A := fun i => cSndA A (cSndA A (cSndA A (fm i)))
    have hbi : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fbi) (arguments 0)) := pa_definable_beta hPA (.const a) (.const b) (.proj 0)
    have hnp : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fnp) (arguments 0)) := (pa_definableFun1_cFst hPA).comp hbi
    have hpl : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fpl) (arguments 0)) :=
      (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp hbi)
    have hm : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fm) (arguments 0)) :=
      (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp hbi)
    have ht : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (ft) (arguments 0)) := (pa_definableFun1_cFst hPA).comp hm
    have hw : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fw) (arguments 0)) :=
      (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp hm)
    have hd : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fd) (arguments 0)) :=
      (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp hm))
    have hh : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fh) (arguments 0)) :=
      (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp hm))
    have hst_code : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => ((fun i =>
        cPairA A (ofNatA A 21) (packFinA A (storeToRegsA A (decodeEnumeratorState A (betaA A a b i)))))) (arguments 0)) := by
      apply (pa_definableFun2_cPair hPA).app₂ (FiniteDefinableFunction.const _)
      apply OpenTuring.Arithmetic.RegisterDefinability.pack hPA
      intro r
      match r with
      | ⟨0, _⟩ => exact hnp
      | ⟨1, _⟩ => exact ht
      | ⟨2, _⟩ => exact hw
      | ⟨4, _⟩ => exact hd
      | ⟨5, _⟩ => exact hh
      | ⟨8, _⟩ => exact hpl
      | ⟨3, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => exact FiniteDefinableFunction.const _
    exact hle.imp ((FiniteDefinable.app₂ (pa_definable2_arithRMReachesExists hPA
      (registerProgram)) (FiniteDefinableFunction.const _) hst_code))
  have hreach_k : SubReachesRegsA A ⟨21, by decide⟩ ⟨21, by decide⟩
      (storeToRegsA A ((initialState (arithmeticOperations A)))) (storeToRegsA A stₖ) := by
    have hind := (pa_induction hPA (P := fun i => leA A i k →
      SubReachesRegsA A ⟨21, by decide⟩ ⟨21, by decide⟩
        (storeToRegsA A ((initialState (arithmeticOperations A)))) (storeToRegsA A (decodeEnumeratorState A (betaA A a b i)))) hP ?_ ?_) k (pa_le_refl hPA k)
    · simpa only [hk, pa_decodeEnumeratorState_encode hPA] using hind
    · intro _
      rw [h0, pa_decodeEnumeratorState_encode hPA]
      rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A)
          (encodeRMStateA A (⟨(⟨21, by decide⟩ : Fin registerDAG.size),
            storeToRegsA A ((initialState (arithmeticOperations A)))⟩ :
            ArithRMState A registerCount registerDAG.size)) with ⟨a₀, b₀, _, h0'⟩
      exact (subReaches22_iff hPA ((initialState (arithmeticOperations A))) ((initialState (arithmeticOperations A)))).mpr
        ⟨zeroA A, a₀, b₀, h0', (fun i hi => absurd hi (pa_not_lt_zero hPA i)), h0'⟩
    · intro m ih hm_le
      have hm_lt : ltA A m k := by
        rcases hm_le with ⟨d, hd⟩
        exact ⟨d, by rw [(basicLaws_of_model hPA).add_succ, ← pa_succ_add hPA, hd]⟩
      have hm_le' : leA A m k := by
        rcases hm_le with ⟨d, hd⟩
        exact ⟨succA A d, by rw [(basicLaws_of_model hPA).add_succ, ← pa_succ_add hPA, hd]⟩
      rcases (subReaches22_iff hPA ((initialState (arithmeticOperations A))) (decodeEnumeratorState A (betaA A a b m))).mp
          (ih hm_le') with ⟨l1, a1, b1, hr1⟩
      have hstep := hsteps m hm_lt
      have hsim := enumStep_sim_registerProgram hPA (decodeEnumeratorState A (betaA A a b m))
      have hce : (stepEnumerator (arithmeticOperations A)) Source.extraAxiomsA (decodeEnumeratorState A (betaA A a b m)) =
          some (decodeEnumeratorState A (betaA A a b (succA A m))) := by
        exact hstep
      rw [hce] at hsim
      rcases hsim with ⟨l2, a2, b2, hr2⟩
      rcases OpenTuring.Arithmetic.BetaTraces.trans hPA hr1 hr2 with ⟨aa, bb, hra⟩
      exact (subReaches22_iff hPA ((initialState (arithmeticOperations A))) (decodeEnumeratorState A (betaA A a b (succA A m)))).mpr
        ⟨addA A l1 l2, aa, bb, hra⟩
  rcases (subReaches22_iff hPA ((initialState (arithmeticOperations A))) stₖ).mp hreach_k with ⟨l_all, a_all, b_all, hr_all⟩
  have hsim_none := enumStep_sim_registerProgram hPA stₖ
  rw [hnone] at hsim_none
  rcases hsim_none with ⟨l_end, a_end, b_end, sk, hr_end, hhalt⟩
  rcases OpenTuring.Arithmetic.BetaTraces.trans hPA hr_all hr_end with ⟨aa, bb, hfin⟩
  exact ⟨addA A l_all l_end, aa, bb, sk, hfin, hhalt⟩

end Berkeley_279.Search.ArithmeticTree
