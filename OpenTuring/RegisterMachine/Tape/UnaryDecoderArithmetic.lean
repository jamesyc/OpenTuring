/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.RegisterMachine.ModelDefinability
public import OpenTuring.RegisterMachine.ModelSimulation.Forward
public import OpenTuring.RegisterMachine.Tape.UnaryDecoder
public import OpenTuring.RegisterMachine.Tape.UnaryLocalArithmetic

/-! Symbolic tape simulation of contextual DAG register programs in arbitrary models of Peano arithmetic. -/

@[expose] public section

namespace OpenTuring.RegisterMachine.UnaryDecoder

open OpenTuring.Encoding.Bits (bits bits_nil bits_cons bits_append)
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Machine.Binary.Terminal OpenTuring.RegisterMachine
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.RegisterMachine.ModelDefinability OpenTuring.RegisterMachine.ModelReachability
open OpenTuring.RegisterMachine.UnaryDecoder.LeftShiftArithHW
open OpenTuring.Machine.Binary.Terminal.Window OpenTuring.RegisterMachine.UnaryFrame
open OpenTuring.Arithmetic.Model.BinaryHistory.ArithBoot

section ListHelpers

abbrev regPrefixA := @regPrefix
abbrev regSuffixA := @regSuffix

theorem regPrefixA_length {A : Type} {R : ℕ} (regs : Fin R → A) (k : Fin R) :
    (regPrefixA regs k).length = k.val :=
  regPrefix_length regs k

theorem ofFn_splitA {A : Type} {R : ℕ} (regs : Fin R → A) (k : Fin R) :
    List.ofFn regs = regPrefixA regs k ++ [regs k] ++ regSuffixA regs k := by
  simpa only [List.append_assoc, List.singleton_append] using ofFn_split regs k

end ListHelpers

section ArithSim


variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in
/-- Canonical arithmetic encoding of a `LeftShiftArithHW` frame in `A ⊨ PA`. -/
noncomputable def frameCodeA (A : Type) [L_arith.Structure A] {N R P : ℕ}
    (hw : LeftShiftArithHW N R) (sitePath : Fin P → List Bool) (ρ : List Bool)
    (s : ArithRMState A R P) (n : A) : A :=
  winCfgA A hw.root (treeWinL hw.winWidth (sitePath s.pc)) (!((sitePath s.pc).headD false))
    (hw.homeGuard ++ ρ)
    (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn s.regs) (zeroA A))))
    (zeroA A)

theorem frameCodeA_ofNat {N R P : ℕ} (hw : LeftShiftArithHW N R)
    (sitePath : Fin P → List Bool) (base : ℤ) (ρ : List Bool)
    (s : State (Fin R) (Fin P)) (n : ℕ) :
    ofNatA A (zConfigToNat (hw.frameZConfig sitePath base ρ s.pc s.regs n)) =
      frameCodeA A hw sitePath ρ (ArithRMState.ofNat A s) (ofNatA A n) := by
  unfold frameZConfig frameCodeA winCfgA zConfigToNat ArithRMState.ofNat
  dsimp only
  simp only [stateToNat, ← pa_ofNat_cPair hPA]
  congr 2
  · rw [← ofNat_zero_eq (A := A), ← bits_nil,
      show (List.ofFn fun r => ofNatA A (s.regs r)) = (List.ofFn s.regs).map (ofNatA A) from
        (List.map_ofFn).symm,
      fileCodeA_ofNat hPA, pa_ofNat_mul hPA,
      show 4 * bits (registerBits (List.ofFn s.regs) []) =
        bits ([false, false] ++ registerBits (List.ofFn s.regs) []) from by
        rw [bits_append]; simp [bits_cons],
      onesCodeA_ofNat hPA, listCodeA_ofNat hPA, ← bits_append,
      listCodeA_ofNat hPA, ← bits_append]
    simp only [List.append_assoc]
  · congr 1
    rw [← ofNat_zero_eq (A := A), listCodeA_ofNat hPA, Nat.mul_zero, Nat.add_zero]

-- Separate the genuinely executed first transition from its model-valued continuation.
-- This is the expansion of ArithReachPos, without importing history reflection here.
private abbrev FirstSegment {N : Nat} (M : TM N) (start finish : A) : Prop :=
  ∃ middle, ArithStepA A M start middle ∧ ArithReach A M middle finish

private theorem firstSegment_append {N : Nat} {M : TM N} {start middle finish : A}
    (first : FirstSegment M start middle) (rest : ArithReach A M middle finish) :
    FirstSegment M start finish := by
  obtain ⟨afterFirst, moved, tail⟩ := first
  exact ⟨afterFirst, moved, arithReach_trans hPA tail rest⟩

private theorem arith_frame_to_cap {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (sitePath : Fin P → List Bool) (ρ : List Bool) {pc : Fin P}
    {qG : Fin N} {cRest : Bool} {rsRest : List Bool}
    (hrunG : twRun1 M atGate f hw.root
        (treeWinL hw.winWidth (sitePath pc)) (treeWinR hw.homeGuard (sitePath pc)) =
      some (qG, [], true :: cRest :: rsRest))
    (regs : Fin R → A) (n : A) :
    FirstSegment M
      (winCfgA A hw.root (treeWinL hw.winWidth (sitePath pc)) (!((sitePath pc).headD false))
        (hw.homeGuard ++
          ρ) (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn regs) (zeroA A))))
        (zeroA A))
      (LocalArithmetic.capCode qG (List.ofFn regs) n
        (listCodeA A (cRest :: rsRest) (listCodeA A ρ (zeroA A)))) := by
  set F := fileCodeA A (List.ofFn regs) (zeroA A)
  set Lbody := onesCodeA A n (mulA A (ofNatA A 4) F)
  set Rrho := listCodeA A ρ (zeroA A)
  set Rwin := listCodeA A (cRest :: rsRest) Rrho
  have htw := twRun1_arithFirstStep hPA M Lbody Rrho atGate f hrunG
  have htw_eq :
    winCfgA A hw.root (treeWinL hw.winWidth (sitePath pc)) (!((sitePath pc).headD false))
      hw.homeGuard Lbody Rrho =
      winCfgA A hw.root (treeWinL hw.winWidth (sitePath pc)) (!((sitePath pc).headD false))
        (hw.homeGuard ++ ρ) Lbody (zeroA A) := by
    unfold winCfgA; rw [listCodeA_append hPA]
  have htw_rhs : winCfgA A qG [] true (cRest :: rsRest) Lbody Rrho =
      cfgRC A qG Lbody (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rwin)) := by
    rw [winCfgA_eq_cfgRC hPA, listCodeA_nil hPA, listCodeA_cons hPA]
    rfl
  rw [htw_eq, htw_rhs] at htw
  exact htw

private theorem arith_winReturn_readSuccess {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (sitePath : Fin P → List Bool) (ρ : List Bool)
    (hreadS1 : M.trans hw.readSuccess true = Transition.go true .right hw.readSuccess)
    {cRest : Bool} {rsRest : List Bool} {tgt : Fin P}
    (hrunR : twRun M hw.atRoot f hw.readSuccess [true] (cRest :: rsRest) =
      some (hw.root, treeWinL hw.winWidth (sitePath tgt), treeWinR hw.homeGuard (sitePath tgt)))
    (regs' : Fin R → A) (n : A) :
    ArithReach A M
      (cfgRC A hw.readSuccess
        (addA A (ofNatA A 1) (mulA A (ofNatA A 8) (fileCodeA A (List.ofFn regs') (zeroA A))))
        (onesCodeA A (succA A n) (listCodeA A (cRest :: rsRest) (listCodeA A ρ (zeroA A)))))
      (winCfgA A hw.root (treeWinL hw.winWidth (sitePath tgt)) (!((sitePath tgt).headD false))
        (hw.homeGuard ++ ρ)
        (onesCodeA A (succA A n) (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn regs') (zeroA A))))
        (zeroA A)) := by
  set F' := fileCodeA A (List.ofFn regs') (zeroA A)
  set Rrho := listCodeA A ρ (zeroA A)
  set Rwin := listCodeA A (cRest :: rsRest) Rrho
  have hD := arith_scanRight_ones hPA M hw.readSuccess hreadS1 (succA A n)
    (addA A (ofNatA A 1) (mulA A (ofNatA A 8) F')) Rwin
  have hL_eq : onesCodeA A (succA A n) (addA A (ofNatA A 1) (mulA A (ofNatA A 8) F')) =
      listCodeA A [true] (onesCodeA A (succA A n) (mulA A (ofNatA A 4) F')) := by
    have h8 : mulA A (ofNatA A 8) F' = mulA A (ofNatA A 2) (mulA A (ofNatA A 4) F') := by
      rw [← pa_mul_assoc hPA, pa_ofNat_mul hPA]
    rw [h8, onesCodeA_succ_left hPA, ← onesCodeA_succ_right hPA, listCodeA_cons hPA,
      listCodeA_nil hPA]
    simp
  rw [hL_eq] at hD
  have hE := twRun_arithSound hPA M
    (onesCodeA A (succA A n) (mulA A (ofNatA A 4) F')) Rrho hw.atRoot f hrunR
  rw [winCfgA_eq_cfgRC hPA] at hE
  have hE_eq :
    winCfgA A hw.root (treeWinL hw.winWidth (sitePath tgt)) (!((sitePath tgt).headD false))
      hw.homeGuard (onesCodeA A (succA A n) (mulA A (ofNatA A 4) F')) Rrho =
      winCfgA A hw.root (treeWinL hw.winWidth (sitePath tgt)) (!((sitePath tgt).headD false))
        (hw.homeGuard ++ ρ) (onesCodeA A (succA A n) (mulA A (ofNatA A 4) F')) (zeroA A) := by
    unfold winCfgA; rw [listCodeA_append hPA]
  rw [hE_eq] at hE
  exact arithReach_trans hPA hD hE

private theorem arith_winReturn_readZero {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (sitePath : Fin P → List Bool) (ρ : List Bool)
    (hreadZ1 : M.trans hw.readZero true = Transition.go true .right hw.readZero)
    {cRest : Bool} {rsRest : List Bool} {tgt : Fin P}
    (hrunR : twRun M hw.atRoot f hw.readZero [true] (cRest :: rsRest) =
      some (hw.root, treeWinL hw.winWidth (sitePath tgt), treeWinR hw.homeGuard (sitePath tgt)))
    (regs' : Fin R → A) (n : A) :
    ArithReach A M
      (cfgRC A hw.readZero
        (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn regs') (zeroA A)))
        (onesCodeA A (succA A n) (listCodeA A (cRest :: rsRest) (listCodeA A ρ (zeroA A)))))
      (winCfgA A hw.root (treeWinL hw.winWidth (sitePath tgt)) (!((sitePath tgt).headD false))
        (hw.homeGuard ++ ρ)
        (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn regs') (zeroA A))))
        (zeroA A)) := by
  set F' := fileCodeA A (List.ofFn regs') (zeroA A)
  set Rrho := listCodeA A ρ (zeroA A)
  set Rwin := listCodeA A (cRest :: rsRest) Rrho
  have hD := arith_scanRight_ones hPA M hw.readZero hreadZ1 (succA A n)
    (mulA A (ofNatA A 4) F') Rwin
  have hL_eq : onesCodeA A (succA A n) (mulA A (ofNatA A 4) F') =
      listCodeA A [true] (onesCodeA A n (mulA A (ofNatA A 4) F')) := by
    rw [onesCodeA_succ_left hPA, listCodeA_cons hPA, listCodeA_nil hPA]
    rfl
  rw [hL_eq] at hD
  have hE := twRun_arithSound hPA M
    (onesCodeA A n (mulA A (ofNatA A 4) F')) Rrho hw.atRoot f hrunR
  rw [winCfgA_eq_cfgRC hPA] at hE
  have hE_eq :
    winCfgA A hw.root (treeWinL hw.winWidth (sitePath tgt)) (!((sitePath tgt).headD false))
      hw.homeGuard (onesCodeA A n (mulA A (ofNatA A 4) F')) Rrho =
      winCfgA A hw.root (treeWinL hw.winWidth (sitePath tgt)) (!((sitePath tgt).headD false))
        (hw.homeGuard ++ ρ) (onesCodeA A n (mulA A (ofNatA A 4) F')) (zeroA A) := by
    unfold winCfgA; rw [listCodeA_append hPA]
  rw [hE_eq] at hE
  exact arithReach_trans hPA hD hE

omit hPA in
private theorem twRun1_atRoot_q {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    {q qOut : Fin N} {wl wr wl' wr' : List Bool}
    (hrun : twRun1 M hw.atRoot f q wl wr = some (qOut, wl', wr')) :
    qOut = hw.root := by
  have stopped : hw.atRoot qOut wl' = true := OpenTuring.Machine.ListWindow.run1_stop (transition := transition M) hrun
  simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at stopped
  exact stopped.1

omit hPA in
private theorem twRun_atRoot_q {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    {q qOut : Fin N} {wl wr wl' wr' : List Bool}
    (hrun : twRun M hw.atRoot f q wl wr = some (qOut, wl', wr')) :
    qOut = hw.root := by
  have stopped : hw.atRoot qOut wl' = true := OpenTuring.Machine.ListWindow.run_stop (transition := transition M) hrun
  simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at stopped
  exact stopped.1

omit hPA in
private theorem twRun1_atGate_wl {N : ℕ} (M : TM N) (f : ℕ)
    {q qOut : Fin N} {wl wr wl' wr' : List Bool}
    (hrun : twRun1 M atGate f q wl wr = some (qOut, wl', wr')) :
    wl' = [] := by
  simpa [atGate] using (OpenTuring.Machine.ListWindow.run1_stop (transition := transition M) hrun)

private theorem arith_chain_entry {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (sitePath : Fin P → List Bool) (ρ : List Bool) (pc : Fin P)
    (chain : ℕ → Fin N) (chain0 : Fin N) (hch0 : chain 0 = chain0)
    (hstep0 : ∀ j,
      1 ≤ j → j ≤ R + 1 → M.trans (chain j) false = Transition.go false .left (chain (j - 1)))
    (hstep1 : ∀ j, 1 ≤ j → j ≤ R + 1 → M.trans (chain j) true = Transition.go true .left (chain j))
    (kReg : Fin R) {cRest : Bool} {rsRest : List Bool}
    (hrunG : twRun1 M atGate f hw.root
        (treeWinL hw.winWidth (sitePath pc)) (treeWinR hw.homeGuard (sitePath pc)) =
      some (chain (kReg.val + 2), [], true :: cRest :: rsRest))
    (regs : Fin R → A) (n : A) :
    FirstSegment M
      (winCfgA A hw.root (treeWinL hw.winWidth (sitePath pc)) (!((sitePath pc).headD false))
        (hw.homeGuard ++
          ρ) (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn regs) (zeroA A))))
        (zeroA A))
      (LocalArithmetic.selectedCode chain0 (regPrefix regs kReg) (regs kReg) (regSuffix regs kReg)
        (onesCodeA A (succA A n) (listCodeA A (cRest :: rsRest) (listCodeA A ρ (zeroA A))))) := by
  have entered := arith_frame_to_cap hPA M hw f sitePath ρ hrunG regs n
  have selected := LocalArithmetic.select hPA M chain (R + 1) hstep0 hstep1
    (regPrefix regs kReg) (regSuffix regs kReg) (regs kReg) n
    (listCodeA A (cRest :: rsRest) (listCodeA A ρ (zeroA A))) (by rw [regPrefix_length]; omega)
  rw [regPrefix_length, ← ofFn_split regs kReg, hch0] at selected
  exact firstSegment_append hPA entered selected

/-- **Halting soundness for `.halt` sites inside any `A ⊨ PA`**. -/
theorem arith_rmHalt_sound {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : Program (Fin R) (Fin P)) (sitePath : Fin P → List Bool) (live : Fin P → Bool)
    (ρ : List Bool)
    (hsites : ∀ pc : Fin P, hw.checkLiveSite M f prog sitePath live pc = true)
    {s : ArithRMState A R P} (hlive : live s.pc = true) (hhalt : prog s.pc = .halt) (n : A) :
    ArithHaltsFrom A M (frameCodeA A hw sitePath ρ s n) := by
  have hls := hsites s.pc
  simp only [checkLiveSite, hlive, ↓reduceIte, Bool.and_eq_true, checkTreeSite_eq, hhalt] at hls
  have hh := twRunHalt_arithSound hPA M
    (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn s.regs) (zeroA A))))
    (listCodeA A ρ (zeroA A)) f hls.2
  have hh_eq :
    winCfgA A hw.root (treeWinL hw.winWidth (sitePath s.pc)) (!((sitePath s.pc).headD false))
      hw.homeGuard (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn s.regs) (zeroA A))))
      (listCodeA A ρ (zeroA A)) = frameCodeA A hw sitePath ρ s n := by
    unfold frameCodeA winCfgA; rw [listCodeA_append hPA]
  rwa [hh_eq] at hh

/-- Every accepted non-halting instruction begins with an actual physical
transition, including jumps whose represented endpoints coincide. -/
theorem arith_rmStep_first {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : Program (Fin R) (Fin P)) (sitePath : Fin P → List Bool) (live : Fin P → Bool)
    (ρ : List Bool)
    (hhw : hw.checkArithHW M = true)
    (hsites : ∀ pc : Fin P, hw.checkLiveSite M f prog sitePath live pc = true)
    {s s' : ArithRMState A R P} (hlive : live s.pc = true)
    (hn_halt : prog s.pc ≠ .halt) (hstep : ArithRMStep A prog s s') (n : A) :
    ∃ n' : A, live s'.pc = true ∧
      ∃ middle, ArithStepA A M (frameCodeA A hw sitePath ρ s n) middle ∧
        ArithReach A M middle (frameCodeA A hw sitePath ρ s' n') := by
  have checkedRows := hw.checked M hhw
  have hchI0 := checkedRows.chains.chainIBase
  have hchD0 := checkedRows.chains.chainDBase
  have hchStep := checkedRows.chains.chainRows
  have hreadS1 := checkedRows.readSuccessOn
  have hreadZ1 := checkedRows.readZeroOn
  have hls := hsites s.pc
  simp only [checkLiveSite, liveSuccsOk_eq, hlive, ↓reduceIte, Bool.and_eq_true] at hls
  rcases hls with ⟨hsucc, hsc⟩
  rw [checkTreeSite_eq] at hsc
  unfold ArithRMStep at hstep
  cases hprog : prog s.pc with
  | halt => exact absurd hprog hn_halt
  | jmp tgt =>
    simp only [hprog] at hstep hsc hsucc
    subst hstep
    rw [hw.runAddress_eq M hw.atRoot (twRun M hw.atRoot) rfl f (sitePath s.pc)] at hsc
    cases hrun : twRun1 M hw.atRoot f hw.root
        (treeWinL hw.winWidth (sitePath s.pc)) (treeWinR hw.homeGuard (sitePath s.pc)) with
    | none => simp [hrun] at hsc
    | some res =>
      rcases res with ⟨qOut, wl', wr'⟩
      have hqOut := twRun1_atRoot_q M hw f hrun
      simp only [hrun, frameIs, Bool.and_eq_true, beq_iff_eq] at hsc
      rcases hsc with ⟨hwl', hwr'⟩
      subst hqOut; subst hwl'; subst hwr'
      have htw := twRun1_arithFirstStep hPA M
        (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn s.regs) (zeroA A))))
        (listCodeA A ρ (zeroA A)) hw.atRoot f hrun
      refine ⟨n, hsucc, ?_⟩
      simpa only [frameCodeA, winCfgA, listCodeA_append hPA] using htw
  | inc kReg nxt =>
    simp only [hprog] at hstep hsc hsucc
    subst hstep
    rw [hw.runAddress_eq M atGate (resumeGate M) (resumeGate_eq M) f (sitePath s.pc)] at hsc
    cases hrunG : twRun1 M atGate f hw.root
        (treeWinL hw.winWidth (sitePath s.pc)) (treeWinR hw.homeGuard (sitePath s.pc)) with
    | none => simp [hrunG] at hsc
    | some resG =>
      rcases resG with ⟨qG, wlG, wrG⟩
      simp only [hrunG, Bool.and_eq_true, decide_eq_true_eq] at hsc
      rcases hsc with ⟨hqG, hback⟩
      subst hqG
      have hwlG := twRun1_atGate_wl M f hrunG
      subst hwlG
      obtain ⟨cRest, rsRest, rfl, hrunR⟩ := hw.backTo_sound M f sitePath hw.readSuccess nxt hback
      let v := s.regs kReg
      have hcentry := arith_chain_entry hPA M hw f sitePath ρ s.pc hw.chainI hw.copy0
        hchI0 (fun j h1 h2 => (hchStep j h1 h2).1) (fun j h1 h2 => (hchStep j h1 h2).2.1)
        kReg hrunG s.regs n
      set Rwin := listCodeA A (cRest :: rsRest) (listCodeA A ρ (zeroA A))
      have changed := LocalArithmetic.increment hPA M hw checkedRows.core
        (regPrefix s.regs kReg) (regSuffix s.regs kReg) v (onesCodeA A (succA A n) Rwin)
      rw [← ofFn_updateReg s.regs kReg (succA A v)] at changed
      have hDE := arith_winReturn_readSuccess hPA M hw f sitePath ρ hreadS1 hrunR
        (OpenTuring.Store.set s.regs kReg (succA A v)) n
      refine ⟨succA A n, hsucc, ?_⟩
      exact firstSegment_append hPA hcentry (arithReach_trans hPA changed hDE)
  | decNZ kReg zNxt nzNxt =>
    simp only [hprog] at hstep hsc hsucc
    simp only [Bool.and_eq_true] at hsucc
    rw [hw.runAddress_eq M atGate (resumeGate M) (resumeGate_eq M) f (sitePath s.pc)] at hsc
    cases hrunG : twRun1 M atGate f hw.root
        (treeWinL hw.winWidth (sitePath s.pc)) (treeWinR hw.homeGuard (sitePath s.pc)) with
    | none => simp [hrunG] at hsc
    | some resG =>
      rcases resG with ⟨qG, wlG, wrG⟩
      simp only [hrunG, Bool.and_eq_true, decide_eq_true_eq] at hsc
      rcases hsc with ⟨⟨hqG, hbackZ⟩, hbackNZ⟩
      subst hqG
      have hwlG := twRun1_atGate_wl M f hrunG
      subst hwlG
      obtain ⟨cRest, rsRest, rfl, hrunZ⟩ := hw.backTo_sound M f sitePath hw.readZero zNxt hbackZ
      obtain ⟨otherBit, otherTail, sameWindow, hrunNZ⟩ :=
        hw.backTo_sound M f sitePath hw.readSuccess nzNxt hbackNZ
      obtain ⟨sameBit, sameTail⟩ := List.cons.inj (List.cons.inj sameWindow).2
      subst otherBit
      subst otherTail
      have hcentry := arith_chain_entry hPA M hw f sitePath ρ s.pc hw.chainD hw.delBegin
        hchD0 (fun j h1 h2 => (hchStep j h1 h2).2.2.1) (fun j h1 h2 =>
          (hchStep j h1 h2).2.2.2)
        kReg hrunG s.regs n
      set Rwin := listCodeA A (cRest :: rsRest) (listCodeA A ρ (zeroA A))
      rcases hstep with ⟨hz, rfl⟩ | ⟨r', hsucc_r, rfl⟩
      · have changed := LocalArithmetic.decrement_zero hPA M hw checkedRows.core
          (regPrefix s.regs kReg) (regSuffix s.regs kReg) (onesCodeA A (succA A n) Rwin)
        rw [← hz, ← ofFn_split s.regs kReg] at changed
        have hDE := arith_winReturn_readZero hPA M hw f sitePath ρ hreadZ1 hrunZ s.regs n
        exact ⟨n, hsucc.1, firstSegment_append hPA hcentry (arithReach_trans hPA changed hDE)⟩
      · have changed := LocalArithmetic.decrement_positive hPA M hw checkedRows.core
          (regPrefix s.regs kReg) (regSuffix s.regs kReg) r' (onesCodeA A (succA A n) Rwin)
        rw [← hsucc_r, ← ofFn_updateReg s.regs kReg r'] at changed
        have hDE := arith_winReturn_readSuccess hPA M hw f sitePath ρ hreadS1 hrunNZ
          (OpenTuring.Store.set s.regs kReg r') n
        exact ⟨succA A n, hsucc.2,
          firstSegment_append hPA hcentry (arithReach_trans hPA changed hDE)⟩

/-- Single-step simulation of `ArithRMStep` in any PA model, forgetting the
first physical transition when only reachability is needed. -/
theorem arith_rmStep_sound {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : Program (Fin R) (Fin P)) (sitePath : Fin P → List Bool) (live : Fin P → Bool)
    (ρ : List Bool)
    (hhw : hw.checkArithHW M = true)
    (hsites : ∀ pc : Fin P, hw.checkLiveSite M f prog sitePath live pc = true)
    {s s' : ArithRMState A R P} (hlive : live s.pc = true)
    (hn_halt : prog s.pc ≠ .halt) (hstep : ArithRMStep A prog s s') (n : A) :
    ∃ n' : A, live s'.pc = true ∧
      ArithReach A M (frameCodeA A hw sitePath ρ s n) (frameCodeA A hw sitePath ρ s' n') := by
  obtain ⟨n', stays, middle, moved, rest⟩ :=
    arith_rmStep_first hPA M hw f prog sitePath live ρ hhw hsites hlive hn_halt hstep n
  exact ⟨n', stays, arithReach_trans hPA (arithReach_single hPA moved) rest⟩

omit hPA in
/-- A live register frame may carry arbitrary internal unary padding. -/
def ArithFrame {N R P : Nat} (hw : LeftShiftArithHW N R)
    (sitePath : Fin P → List Bool) (live : Fin P → Bool) (ρ : List Bool)
    (s : ArithRMState A R P) (z : A) : Prop :=
  live s.pc = true ∧ ∃ n, z = frameCodeA A hw sitePath ρ s n

/-- Only the concrete tape graph is decoder-specific; the generic encoded
frame lemma handles counter labels and the shape of the register tuple. -/
theorem arithFrame_defined {N R P : Nat} (hw : LeftShiftArithHW N R)
    (sitePath : Fin P → List Bool) (live : Fin P → Bool) (ρ : List Bool) :
    Definable2 A (ModelSimulation.EncodedFrame (ArithFrame hw sitePath live ρ)) := by
  apply ModelSimulation.encodedFrame_defined hPA
  intro pc
  change Definable2 A (fun u z => live pc = true ∧
    ∃ n, z = frameCodeA A hw sitePath ρ ⟨pc, unpackFinA A R (cSndA A u)⟩ n)
  refine (Definable2.const (live pc = true)).and ?_
  let gReg : Fin R → A → A := fun r u => unpackFinA A R (cSndA A u) r
  have hgReg : ∀ r : Fin R, DefinableFun1 A (gReg r) := fun r =>
    DefinableFun1.comp (f := fun z => unpackFinA A R z r)
      (pa_definableFun1_unpackFinA hPA r) (pa_definableFun1_cSnd hPA)
  have hfile :
    DefinableFun1 A (fun u => fileCodeA A ((List.finRange R).map (fun r => gReg r u))
    (zeroA A)) :=
    pa_definableFun1_fileCode_map hPA (List.finRange R) gReg hgReg
  let winTerm : A → A → A := fun u n =>
    winCfgA A hw.root (treeWinL hw.winWidth (sitePath pc)) (!((sitePath pc).headD false))
      (hw.homeGuard ++ ρ)
      (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A ((List.finRange R).map (fun r => gReg r u))
        (zeroA A))))
      (zeroA A)
  have hwinTerm : DefinableFun2 A winTerm := by
    dsimp only [winTerm]
    unfold winCfgA
    exact DefinableFun2.app2 (pa_definableFun2_cPair hPA)
      (DefinableFun2.const (ofNatA A (hw.root.val + 1)))
      (DefinableFun2.app2 (pa_definableFun2_cPair hPA)
        (DefinableFun2.app2 DefinableFun2.add
          (DefinableFun2.const (ofNatA A (bits (treeWinL hw.winWidth (sitePath pc)))))
          (DefinableFun2.app2 DefinableFun2.mul
            (DefinableFun2.const (pow2A A (ofNatA A (treeWinL hw.winWidth (sitePath pc)).length)))
            (DefinableFun2.app2 (pa_definableFun2_onesCode hPA)
              DefinableFun2.snd
              (DefinableFun2.app2 DefinableFun2.mul
                (DefinableFun2.const (ofNatA A 4))
                (DefinableFun2.comp_left hfile)))))
        (DefinableFun2.const (cPairA A (ofNatA A (if !((sitePath pc).headD false) then 1 else 0))
          (listCodeA A (hw.homeGuard ++ ρ) (zeroA A)))))
  have code (u n : A) :
      frameCodeA A hw sitePath ρ ⟨pc, unpackFinA A R (cSndA A u)⟩ n = winTerm u n := by
    simp only [frameCodeA, winTerm, gReg, List.ofFn_eq_map]
  simp only [code]
  refine Definable2.of_pair hPA (p := fun u z => ∃ n, z = winTerm u n) (Definable1.ex ?_)
  exact Definable2.eq_fun2
    (DefinableFun2.comp_left (pa_definableFun1_cSnd hPA))
    (DefinableFun2.app2 (g := winTerm) hwinTerm
      (DefinableFun2.comp_left (pa_definableFun1_cFst hPA)) DefinableFun2.snd)

/-- Lift a register halting trajectory through the concrete unary decoder. -/
theorem arith_haltsFrom_of_rmHalts {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : Program (Fin R) (Fin P)) (sitePath : Fin P → List Bool) (live : Fin P → Bool)
    (ρ : List Bool)
    (hhw : hw.checkArithHW M = true)
    (hsites : ∀ pc : Fin P, hw.checkLiveSite M f prog sitePath live pc = true)
    (s₀ : ArithRMState A R P) (hstart : live s₀.pc = true) (n₀ : A)
    (hrm : ArithRMHalts A prog s₀) :
    ArithHaltsFrom A M (frameCodeA A hw sitePath ρ s₀ n₀) := by
  refine ModelSimulation.halts_of_register_halts hPA (program := prog) (machine := M)
    (arithFrame_defined hPA hw sitePath live ρ) ?_ ?_ ⟨hstart, n₀, rfl⟩ hrm
  · intro s t z represented running edge
    obtain ⟨active, n, rfl⟩ := represented
    obtain ⟨n', stays, reached⟩ :=
      arith_rmStep_sound hPA M hw f prog sitePath live ρ hhw hsites active running edge n
    exact ⟨_, reached, stays, n', rfl⟩
  · intro s z represented stopped
    obtain ⟨active, n, rfl⟩ := represented
    exact arith_rmHalt_sound hPA M hw f prog sitePath live ρ hsites active stopped n

end ArithSim

end OpenTuring.RegisterMachine.UnaryDecoder
