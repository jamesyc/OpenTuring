/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Arithmetic.Model.BinaryHistory.Progress
public import OpenTuring.RegisterMachine.ModelReflection
public import OpenTuring.RegisterMachine.Tape.UnaryDecoderArithmetic

@[expose] public section
namespace OpenTuring.RegisterMachine.UnaryDecoder

open OpenTuring.Encoding.Bits (bits bits_nil bits_cons bits_mod_two bits_div_two bits_append bits_replicate_true bits_lt_pow2)
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Machine.Binary.Terminal
open OpenTuring.RegisterMachine OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.RegisterMachine.ModelDefinability OpenTuring.RegisterMachine.ModelReachability
open OpenTuring.RegisterMachine.UnaryDecoder OpenTuring.RegisterMachine.UnaryDecoder.LeftShiftArithHW
open OpenTuring.Machine.Binary.Terminal.Window OpenTuring.RegisterMachine.UnaryFrame
open OpenTuring.RegisterMachine.ModelTransfer

/-! Positive progress for live unary register instructions and reflection of coded halting. -/

section PositiveStep

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem twRun1_arithReachPos {N : ℕ} (M : TM N) (Lext Rext : A)
    (stop : Fin N → List Bool → Bool) (f : ℕ)
    {q q' : Fin N} {wl wl' : List Bool} {c c' : Bool} {rs rs' : List Bool}
    (hrun : twRun1 M stop f q wl (c :: rs) = some (q', wl', c' :: rs')) :
    ArithReachPos A M (winCfgA A q wl c rs Lext Rext) (winCfgA A q' wl' c' rs' Lext Rext) :=
  twRun1_arithFirstStep hPA M Lext Rext stop f hrun

private theorem pa_two_mul_two' (x : A) :
    mulA A (ofNatA A 2) (mulA A (ofNatA A 2) x) = mulA A (ofNatA A 4) x := by
  rw [← pa_mul_assoc hPA, pa_ofNat_mul hPA]

omit hPA in
private theorem twRun1_atRoot_q' {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    {q qOut : Fin N} {wl wr wl' wr' : List Bool}
    (hrun : twRun1 M hw.atRoot f q wl wr = some (qOut, wl', wr')) :
    qOut = hw.root := by
  have stopped : hw.atRoot qOut wl' = true := OpenTuring.Machine.ListWindow.run1_stop (transition := transition M) hrun
  simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at stopped
  exact stopped.1

omit hPA in
private theorem twRun_atRoot_q' {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    {q qOut : Fin N} {wl wr wl' wr' : List Bool}
    (hrun : twRun M hw.atRoot f q wl wr = some (qOut, wl', wr')) :
    qOut = hw.root := by
  have stopped : hw.atRoot qOut wl' = true := OpenTuring.Machine.ListWindow.run_stop (transition := transition M) hrun
  simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at stopped
  exact stopped.1

omit hPA in
private theorem twRun1_atGate_wl' {N : ℕ} (M : TM N) (f : ℕ)
    {q qOut : Fin N} {wl wr wl' wr' : List Bool}
    (hrun : twRun1 M atGate f q wl wr = some (qOut, wl', wr')) :
    wl' = [] := by
  simpa [atGate] using (OpenTuring.Machine.ListWindow.run1_stop (transition := transition M) hrun)

private theorem pa_pow2_ne_zero (x : A) : pow2A A x ≠ zeroA A := by
  intro hz
  have hpos := pa_pow2_pos hPA x
  rw [hz] at hpos
  exact pa_lt_irrefl hPA (zeroA A) hpos

private theorem listCodeA_inj_same_len {xs ys : List Bool} (hlen : xs.length = ys.length)
    {t₁ t₂ : A} (heq : listCodeA A xs t₁ = listCodeA A ys t₂) :
    bits xs = bits ys ∧ t₁ = t₂ := by
  unfold listCodeA at heq
  rw [← hlen] at heq
  have hne := pa_pow2_ne_zero hPA (ofNatA A xs.length)
  have hlt1 : ltA A (ofNatA A (bits xs)) (pow2A A (ofNatA A xs.length)) := by
    rw [pa_pow2_ofNat hPA]; exact (pa_ofNat_lt_iff hPA).mpr (bits_lt_pow2 xs)
  have hlt2 : ltA A (ofNatA A (bits ys)) (pow2A A (ofNatA A xs.length)) := by
    rw [pa_pow2_ofNat hPA]
    exact (pa_ofNat_lt_iff hPA).mpr (by rw [hlen]; exact bits_lt_pow2 ys)
  have heq1 : addA A (mulA A (pow2A A (ofNatA A xs.length)) t₁) (ofNatA A (bits xs)) =
      addA A (mulA A (pow2A A (ofNatA A xs.length)) t₂) (ofNatA A (bits ys)) := by
    rw [pa_add_comm hPA _ (ofNatA A (bits xs)),
      pa_add_comm hPA _ (ofNatA A (bits ys))]
    exact heq
  have hdiv1 := pa_div_eq_of_eq_mul_add hPA hne (rfl : addA A (mulA A _ t₁) _ = _) hlt1
  have hdiv2 := pa_div_eq_of_eq_mul_add hPA hne heq1 hlt2
  exact ⟨pa_ofNat_inj hPA (hdiv1.2.symm.trans hdiv2.2), hdiv1.1.symm.trans hdiv2.1⟩

private theorem pa_two_mul_inj {x y : A} (h : mulA A (ofNatA A 2) x = mulA A (ofNatA A 2) y) :
    x = y := by
  have h1 := pa_div_two_mul_add hPA false x
  have h2 := pa_div_two_mul_add hPA false y
  simp only [Bool.false_eq_true, ↓reduceIte, pa_ofNat_zero, pa_zero_add hPA] at h1 h2
  rw [← h1, h, h2]

private theorem pa_even_ne_odd (x y : A) :
    mulA A (ofNatA A 2) x ≠ addA A (ofNatA A 1) (mulA A (ofNatA A 2) y) := by
  intro h
  have hm1 := pa_mod_two_mul_add hPA false x
  have hm2 := pa_mod_two_mul_add hPA true y
  simp only [Bool.false_eq_true, ↓reduceIte, pa_ofNat_zero, pa_zero_add hPA] at hm1
  simp only [↓reduceIte] at hm2
  rw [h, hm2] at hm1
  exact (basicLaws_of_model hPA).succ_ne_zero (zeroA A) hm1

private theorem onesCodeA_even_inj (n : A) :
    ∀ n' x y : A,
      onesCodeA A n (mulA A (ofNatA A 2) x) = onesCodeA A n' (mulA A (ofNatA A 2) y) →
      n = n' ∧ x = y := by
  let P : A → Prop := fun k =>
    ∀ w : A,
      onesCodeA A k (mulA A (ofNatA A 2) (cFstA A (cSndA A w))) =
        onesCodeA A (cFstA A w) (mulA A (ofNatA A 2) (cSndA A (cSndA A w))) →
      k = cFstA A w ∧ cFstA A (cSndA A w) = cSndA A (cSndA A w)
  have hdef : Definable1 A P := by
    refine Definable1.all ?_
    have fn' : DefinableFun1 A (cFstA A) := pa_definableFun1_cFst hPA
    have fx : DefinableFun1 A (fun w => cFstA A (cSndA A w)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have fy : DefinableFun1 A (fun w => cSndA A (cSndA A w)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have hlhs :
      DefinableFun2 A (fun k w => onesCodeA A k (mulA A (ofNatA A 2) (cFstA A (cSndA A w)))) :=
      DefinableFun2.app2 (pa_definableFun2_onesCode hPA) DefinableFun2.fst
        (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const (ofNatA A 2))
          (DefinableFun2.comp_right fx))
    have hrhs :
      DefinableFun2 A (fun _ w => onesCodeA A (cFstA A w) (mulA A (ofNatA A 2) (cSndA A
      (cSndA A w)))) :=
      DefinableFun2.app2 (pa_definableFun2_onesCode hPA) (DefinableFun2.comp_right fn')
        (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const (ofNatA A 2))
          (DefinableFun2.comp_right fy))
    exact (Definable2.eq_fun2 hlhs hrhs).imp
      ((Definable2.eq_fun2 DefinableFun2.fst (DefinableFun2.comp_right fn')).and
        (Definable2.of_right (Definable1.eq_funs fx fy)))
  have hall : ∀ k : A, P k := by
    refine pa_induction hPA (P := P) hdef ?_ ?_
    · intro w heq
      rw [onesCodeA_zero hPA] at heq
      rcases pa_cases hPA (cFstA A w) with h0 | ⟨m', hm'⟩
      · rw [h0, onesCodeA_zero hPA] at heq
        exact ⟨h0.symm, pa_two_mul_inj hPA heq⟩
      · rw [hm', onesCodeA_succ_left hPA] at heq
        exact absurd heq (pa_even_ne_odd hPA _ _)
    · intro k ih w heq
      rw [onesCodeA_succ_left hPA] at heq
      rcases pa_cases hPA (cFstA A w) with h0 | ⟨m', hm'⟩
      · rw [h0, onesCodeA_zero hPA] at heq
        exact absurd heq.symm (pa_even_ne_odd hPA _ _)
      · rw [hm', onesCodeA_succ_left hPA] at heq
        have hinner : onesCodeA A k (mulA A (ofNatA A 2) (cFstA A (cSndA A w))) =
            onesCodeA A m' (mulA A (ofNatA A 2) (cSndA A (cSndA A w))) := by
          have hd1 :=
            pa_div_two_mul_add hPA true (onesCodeA A k (mulA A (ofNatA A 2) (cFstA A (cSndA A w))))
          have hd2 :=
            pa_div_two_mul_add hPA true (onesCodeA A m' (mulA A (ofNatA A 2) (cSndA A (cSndA A w))))
          simp only [↓reduceIte] at hd1 hd2
          rw [← hd1, heq, hd2]
        let w' := cPairA A m' (cSndA A w)
        have hw'1 : cFstA A w' = m' := by simp [w', cFstA, pa_cUnpair_cPair hPA]
        have hw'2 : cSndA A w' = cSndA A w := by simp [w', cSndA, pa_cUnpair_cPair hPA]
        have hres := ih w' (by simpa [hw'1, hw'2] using hinner)
        rw [hw'1, hw'2] at hres
        exact ⟨by rw [hm', hres.1], hres.2⟩
  intro n' x y heq
  let w := cPairA A n' (cPairA A x y)
  have hw := hall n w (by simpa [w, cFstA, cSndA, pa_cUnpair_cPair hPA] using heq)
  simpa [w, cFstA, cSndA, pa_cUnpair_cPair hPA] using hw

private theorem fileCodeA_inj :
    ∀ {xs ys : List A}, xs.length = ys.length →
      fileCodeA A xs (zeroA A) = fileCodeA A ys (zeroA A) → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, heq => by
    simp only [fileCodeA] at heq
    have h1 := onesCodeA_even_inj hPA (succA A x) (succA A y)
      (fileCodeA A xs (zeroA A)) (fileCodeA A ys (zeroA A)) heq
    have hxy : x = y := (basicLaws_of_model hPA).succ_inj h1.1
    have hxs : xs = ys := fileCodeA_inj (by simp at hlen; omega) h1.2
    rw [hxy, hxs]

private theorem frameCodeA_regs_eq {N R P : ℕ} (hw : LeftShiftArithHW N R)
    (sitePath : Fin P → List Bool) (ρ : List Bool)
    {s₁ s₂ : ArithRMState A R P} {n₁ n₂ : A}
    (heq : frameCodeA A hw sitePath ρ s₁ n₁ = frameCodeA A hw sitePath ρ s₂ n₂) :
    s₁.regs = s₂.regs := by
  unfold frameCodeA winCfgA at heq
  have hL := (pa_cPair_inj hPA (pa_cPair_inj hPA heq).2).1
  have hlen : (treeWinL hw.winWidth (sitePath s₁.pc)).length =
      (treeWinL hw.winWidth (sitePath s₂.pc)).length := by
    rw [treeWinL_length, treeWinL_length]
  rcases listCodeA_inj_same_len hPA hlen hL with ⟨_, hones⟩
  rw [← pa_two_mul_two' hPA, ← pa_two_mul_two' hPA] at hones
  rcases onesCodeA_even_inj hPA n₁ n₂ _ _ hones with ⟨_, h2f⟩
  have hlist : List.ofFn s₁.regs = List.ofFn s₂.regs :=
    fileCodeA_inj hPA (by simp) (pa_two_mul_inj hPA h2f)
  funext r
  have hget := congrArg (fun l => l[r.val]?) hlist
  simpa [List.getElem?_ofFn, r.isLt] using hget

/-- **Positive-step (`≥ 1` TM step) simulation of any live non-halt `ArithRMStep`** inside `A ⊨ PA`.
100% parametric (zero `decide` over concrete program sites!). -/
theorem arith_rmStep_sound_pos {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : Program (Fin R) (Fin P)) (sitePath : Fin P → List Bool) (live : Fin P → Bool)
    (ρ : List Bool)
    (hhw : hw.checkArithHW M = true)
    (hsites : ∀ pc : Fin P, hw.checkLiveSite M f prog sitePath live pc = true)
    {s s' : ArithRMState A R P} (hlive : live s.pc = true)
    (hn_halt : prog s.pc ≠ .halt) (hstep : ArithRMStep A prog s s') (n : A) :
    ∃ n' : A, live s'.pc = true ∧
      ArithReachPos A M (frameCodeA A hw sitePath ρ s n) (frameCodeA A hw sitePath ρ s' n') := by
  have hls := hsites s.pc
  simp only [checkLiveSite, liveSuccsOk_eq, hlive, ↓reduceIte, Bool.and_eq_true] at hls
  rcases hls with ⟨hsucc, hsc⟩
  cases hprog : prog s.pc with
  | halt => exact absurd hprog hn_halt
  | jmp tgt =>
    unfold ArithRMStep at hstep
    simp only [hprog] at hstep hsc hsucc
    subst hstep
    rw [checkTreeSite_eq] at hsc
    simp only [hprog] at hsc
    rw [hw.runAddress_eq M hw.atRoot (twRun M hw.atRoot) rfl f (sitePath s.pc)] at hsc
    cases hrun : twRun1 M hw.atRoot f hw.root
        (treeWinL hw.winWidth (sitePath s.pc)) (treeWinR hw.homeGuard (sitePath s.pc)) with
    | none => simp [hrun] at hsc
    | some res =>
      rcases res with ⟨qOut, wl', wr'⟩
      have hqOut := twRun1_atRoot_q' M hw f hrun
      simp only [hrun, frameIs, Bool.and_eq_true, beq_iff_eq] at hsc
      rcases hsc with ⟨hwl', hwr'⟩
      subst hqOut; subst hwl'; subst hwr'
      have htw := twRun1_arithReachPos hPA M
        (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn s.regs) (zeroA A))))
        (listCodeA A ρ (zeroA A)) hw.atRoot f hrun
      refine ⟨n, hsucc, ?_⟩
      simpa only [frameCodeA, winCfgA, listCodeA_append hPA] using htw
  | inc kReg nxt =>
    rcases arith_rmStep_sound hPA M hw f prog sitePath live ρ hhw hsites hlive hn_halt hstep n with
      ⟨n', hlive', hreach⟩
    have hne : frameCodeA A hw sitePath ρ s n ≠ frameCodeA A hw sitePath ρ s' n' := by
      intro heq
      have hregs := frameCodeA_regs_eq hPA hw sitePath ρ heq
      unfold ArithRMStep at hstep; simp only [hprog] at hstep; subst hstep
      have hr : s.regs kReg = succA A (s.regs kReg) := by
        simpa only [OpenTuring.Store.get_set] using congrFun hregs kReg
      have hlt : ltA A (s.regs kReg) (succA A (s.regs kReg)) :=
        ⟨zeroA A, by rw [(basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]⟩
      rw [← hr] at hlt; exact pa_lt_irrefl hPA _ hlt
    exact ⟨n', hlive', arithReachPos_of_ne hPA hreach hne⟩
  | decNZ kReg zNxt nzNxt =>
    have hstep0 := hstep
    unfold ArithRMStep at hstep
    simp only [hprog] at hstep
    rcases hstep with ⟨hz, rfl⟩ | ⟨r', hsucc_r, rfl⟩
    · -- Zero branch: `twRun1_arithReachPos` at gate entry + existing gadget & return reaches!
      have checkedRows := hw.checked M hhw
      have hchD0 := checkedRows.chainDBase
      have hdelB0 := checkedRows.delBeginOff
      have hdelB1 := checkedRows.delBeginOn
      have hdelT0 := checkedRows.delTestOff
      have hretZ0 := checkedRows.returnZeroOff
      have hretZ1 := checkedRows.returnZeroOn
      have hreadZ1 := checkedRows.readZeroOn
      have hchD_step (j : Nat) (positive : 1 ≤ j) (bounded : j ≤ R + 1) :=
        (checkedRows.chainRows j positive bounded).2.2
      simp only [hprog, Bool.and_eq_true] at hsucc
      rw [checkTreeSite_eq] at hsc
      simp only [hprog] at hsc
      rw [hw.runAddress_eq M atGate (resumeGate M) (resumeGate_eq M) f (sitePath s.pc)] at hsc
      cases hrunG : twRun1 M atGate f hw.root
          (treeWinL hw.winWidth (sitePath s.pc)) (treeWinR hw.homeGuard (sitePath s.pc)) with
      | none => simp [hrunG] at hsc
      | some resG =>
        rcases resG with ⟨qG, wlG, wrG⟩
        simp only [hrunG, Bool.and_eq_true, decide_eq_true_eq] at hsc
        rcases hsc with ⟨⟨hqG, hbackZ⟩, _⟩
        subst hqG
        have hwlG := twRun1_atGate_wl' M f hrunG
        subst hwlG
        unfold backTo at hbackZ
        cases wrG with
        | nil => simp at hbackZ
        | cons bG rest =>
          cases bG with
          | false => simp at hbackZ
          | true =>
            dsimp only at hbackZ
            rw [hw.runReturn_eq M f hw.readZero [true] rest] at hbackZ
            cases hrest_eq : rest with
            | nil =>
              cases f with
              | zero => simp [twRun_zero] at hbackZ
              | succ _ =>
                rw [hrest_eq] at hbackZ; rw [twRun_succ] at hbackZ
                by_cases hat : hw.atRoot hw.readZero [true] = true
                · simp [hat, frameIs, treeWinR] at hbackZ
                · simp [hat, twStep] at hbackZ
            | cons cRest rsRest =>
              rw [hrest_eq] at hrunG hbackZ
              cases hrunZ : twRun M hw.atRoot f hw.readZero [true] (cRest :: rsRest) with
              | none => simp [hrunZ] at hbackZ
              | some resZ =>
                rcases resZ with ⟨qZ, wlZ, wrZ⟩
                have hqZ := twRun_atRoot_q' M hw f hrunZ
                simp only [hrunZ, frameIs, Bool.and_eq_true, beq_iff_eq] at hbackZ
                rcases hbackZ with ⟨hwlZ, hwrZ⟩
                subst hqZ; subst hwlZ; subst hwrZ
                let pre := regPrefixA s.regs kReg
                let post := regSuffixA s.regs kReg
                set F := fileCodeA A (List.ofFn s.regs) (zeroA A)
                set Fpost := fileCodeA A post (zeroA A)
                set Lbody := onesCodeA A n (mulA A (ofNatA A 4) F)
                set Rrho := listCodeA A ρ (zeroA A)
                set Rwin := listCodeA A (cRest :: rsRest) Rrho
                set Rpre := revFileCodeA A pre (mulA A (ofNatA A 4) (onesCodeA A (succA A n) Rwin))
                have htw_pos : ArithReachPos A M
                    (frameCodeA A hw sitePath ρ s n)
                    (cfgRC A (hw.chainD (kReg.val +
                      2)) Lbody (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rwin))) := by
                  have htw := twRun1_arithReachPos hPA M Lbody Rrho atGate f hrunG
                  have h1 : winCfgA A hw.root (treeWinL hw.winWidth (sitePath s.pc))
                      (!((sitePath s.pc).headD false)) hw.homeGuard Lbody Rrho =
                      frameCodeA A hw sitePath ρ s n := by
                    unfold frameCodeA winCfgA; rw [listCodeA_append hPA]
                  have h2 :
                    winCfgA A (hw.chainD (kReg.val + 2)) [] true (cRest :: rsRest) Lbody Rrho =
                      cfgRC A (hw.chainD (kReg.val +
                        2)) Lbody (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rwin)) := by
                    rw [winCfgA_eq_cfgRC hPA, listCodeA_nil hPA, listCodeA_cons hPA]; rfl
                  rwa [h1, h2] at htw
                have htop0 := (hchD_step (kReg.val + 2) (by omega) (by omega)).1
                have htop1 := (hchD_step (kReg.val + 2) (by omega) (by omega)).2
                have hscanL := arith_scanLeft_ones hPA M (hw.chainD (kReg.val + 2)) htop1 n
                  (mulA A (ofNatA A 4) F) Rwin
                have h4F :
                  mulA A (ofNatA A 4) F =
                  addA A (ofNatA A 0) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) F)) := by
                  rw [pa_ofNat_zero, pa_zero_add hPA, pa_two_mul_two' hPA]
                have hs_last : ArithStepA A M
                    (cfgRC A (hw.chainD (kReg.val + 2)) (mulA A (ofNatA A 4) F)
                      (onesCodeA A n (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rwin))))
                    (cfgRC A (hw.chainD (kReg.val + 2)) (mulA A (ofNatA A 2) F)
                      (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin))) := by
                  rw [← onesCodeA_succ_right hPA, onesCodeA_succ_left hPA, h4F]
                  simpa [pa_ofNat_zero, pa_zero_add hPA, onesCodeA_succ_left hPA] using
                    arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
                      (L' := mulA A (ofNatA A 2) F) (R := onesCodeA A n Rwin) htop1
                have hfile_split : F = fileCodeA A pre (addA A (ofNatA A 1)
                    (mulA A (ofNatA A 2) (onesCodeA A (s.regs kReg)
                      (mulA A (ofNatA A 2) Fpost)))) := by
                  dsimp only [F, pre, post, Fpost]
                  rw [ofFn_splitA s.regs kReg, fileCodeA_append, fileCodeA_append, fileCodeA,
                    fileCodeA,
                    onesCodeA_succ_left hPA]
                have hB2 : ArithStepA A M
                    (cfgRC A (hw.chainD (kReg.val + 2)) (mulA A (ofNatA A 2) F)
                      (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin)))
                    (cfgRC A (hw.chainD (pre.length + 1))
                      (fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2)
                        (onesCodeA A (s.regs kReg) (mulA A (ofNatA A 2) Fpost)))))
                      (mulA A (ofNatA A 4) (onesCodeA A (succA A n) Rwin))) := by
                  rw [hfile_split]
                  have hL0 : mulA A (ofNatA A 2) (fileCodeA A pre (addA A (ofNatA A 1)
                      (mulA A (ofNatA A 2) (onesCodeA A (s.regs kReg)
                        (mulA A (ofNatA A 2) Fpost))))) =
                      addA A (ofNatA A 0) (mulA A (ofNatA A 2) _) :=
                        (by rw [pa_ofNat_zero, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                  have hR0 : mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin) =
                      addA A (ofNatA A 0) (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin)) :=
                    (by rw [pa_ofNat_zero, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                  rw [hL0, hR0]
                  have hst := arithStepA_cfgRC_L hPA (b := false) (c := false) (w := false)
                    (L' := fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2)
                      (onesCodeA A (s.regs kReg) (mulA A (ofNatA A 2) Fpost)))))
                    (R := onesCodeA A (succA A n) Rwin) htop0
                  have hpre_len : pre.length = kReg.val := regPrefixA_length s.regs kReg
                  have hsub : kReg.val + 2 - 1 = pre.length + 1 := by omega
                  rw [hsub] at hst
                  simpa [pa_ofNat_zero, pa_zero_add hPA, pa_two_mul_two' hPA] using hst
                have hpre_len : pre.length = kReg.val := regPrefixA_length s.regs kReg
                have hB3 := arith_chainScan hPA M hw.chainD (R + 1)
                  (fun j h1 h2 => (hchD_step j h1 h2).1) (fun j h1 h2 => (hchD_step j h1 h2).2)
                  pre (by omega) true
                  (onesCodeA A (s.regs kReg) (mulA A (ofNatA A 2) Fpost))
                  (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin))
                rw [hchD0, pa_two_mul_two' hPA] at hB3
                rw [show (if true = true then 1 else 0) = 1 from rfl] at hB3
                have hC1 : ArithReach A M
                    (cfgRC A hw.delBegin (onesCodeA A (s.regs kReg) (mulA A (ofNatA A 2) Fpost))
                      (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)))
                    (cfgRC A hw.retZ (mulA A (ofNatA A 2) Fpost)
                      (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre))) := by
                  rw [hz, onesCodeA_zero hPA]
                  have hF0 :
                    mulA A (ofNatA A 2) Fpost = addA A (ofNatA A 0) (mulA A (ofNatA A 2) Fpost) :=
                    (by rw [pa_ofNat_zero, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                  have hs1 : ArithStepA A M
                      (cfgRC A hw.delBegin (mulA A (ofNatA A 2) Fpost) (addA A (ofNatA A 1)
                        (mulA A (ofNatA A 2) Rpre)))
                      (cfgRC A hw.delTest Fpost (mulA A (ofNatA A 2) (addA A (ofNatA A 1)
                        (mulA A (ofNatA A 2) Rpre)))) := by
                    rw [hF0]
                    simpa [pa_ofNat_zero, pa_zero_add hPA] using
                      arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true) (L' := Fpost)
                        (R := Rpre) hdelB1
                  have hs2 : ArithStepA A M
                      (cfgRC A hw.delTest Fpost (mulA A (ofNatA A 2) (addA A (ofNatA A 1)
                        (mulA A (ofNatA A 2) Rpre))))
                      (cfgRC A hw.retZ (mulA A (ofNatA A 2) Fpost) (addA A (ofNatA A 1)
                        (mulA A (ofNatA A 2) Rpre))) := by
                    have hR0 :
                      mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)) =
                        addA A (ofNatA A 0) (mulA A (ofNatA A 2) (addA A (ofNatA A 1)
                          (mulA A (ofNatA A 2) Rpre))) :=
                      (by rw [pa_ofNat_zero, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                    rw [hR0]
                    simpa [pa_ofNat_zero, pa_zero_add hPA] using
                      arithStepA_cfgRC_R hPA (b := false) (w := false)
                        (L := Fpost) (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)) hdelT0
                  exact arithReach_trans hPA (arithReach_single hPA hs1) (arithReach_single hPA hs2)
                have hC2 := arith_decZeroReturn hPA M hw.retZ hw.delBegin hw.delTest hw.readZero
                  hretZ0 hretZ1 hdelB0 hdelB1 hdelT0 pre (mulA A (ofNatA A 2) Fpost)
                  (onesCodeA A (succA A n) Rwin)
                have hfile_eq :
                  fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2)
                  (mulA A (ofNatA A 2) Fpost))) = F := by
                  dsimp only [F, pre, post, Fpost]
                  rw [ofFn_splitA s.regs kReg, fileCodeA_append, fileCodeA_append, fileCodeA,
                    fileCodeA,
                    hz, onesCodeA_succ_left hPA, onesCodeA_zero hPA]
                rw [hfile_eq] at hC2
                have hD := arith_scanRight_ones hPA M hw.readZero hreadZ1 (succA A n)
                  (mulA A (ofNatA A 4) F) Rwin
                have hL_eq : onesCodeA A (succA A n) (mulA A (ofNatA A 4) F) =
                    listCodeA A [true] Lbody := by
                  rw [onesCodeA_succ_left hPA, listCodeA_cons hPA, listCodeA_nil hPA]; rfl
                rw [hL_eq] at hD
                have hE := twRun_arithSound hPA M Lbody Rrho hw.atRoot f hrunZ
                rw [winCfgA_eq_cfgRC hPA] at hE
                have hE_eq :
                  winCfgA A hw.root (treeWinL hw.winWidth (sitePath zNxt))
                  (!((sitePath zNxt).headD false))
                    hw.homeGuard Lbody Rrho = frameCodeA A hw sitePath ρ ⟨zNxt, s.regs⟩ n := by
                  unfold frameCodeA winCfgA; rw [listCodeA_append hPA]
                rw [hE_eq] at hE
                refine ⟨n, hsucc.1, ?_⟩
                exact arithReachPos_trans_right hPA htw_pos
                  (arithReach_trans hPA hscanL
                    (arithReach_trans hPA (arithReach_single hPA hs_last)
                      (arithReach_trans hPA (arithReach_single hPA hB2)
                        (arithReach_trans hPA hB3
                          (arithReach_trans hPA hC1
                            (arithReach_trans hPA hC2 (arithReach_trans hPA hD hE)))))))
    -- Nonzero branch: `s'.regs kReg ≠ s.regs kReg` implies `frameCodeA ≠ frameCodeA'`
    · rcases arith_rmStep_sound hPA M hw f prog sitePath live ρ hhw hsites hlive hn_halt hstep0
        n with
        ⟨n', hlive', hreach⟩
      have hne : frameCodeA A hw sitePath ρ s n ≠
          frameCodeA A hw sitePath ρ ⟨nzNxt, OpenTuring.Store.set s.regs kReg r'⟩ n' := by
        intro heq
        have hregs := frameCodeA_regs_eq hPA hw sitePath ρ heq
        have hr : s.regs kReg = r' := by
          simpa only [OpenTuring.Store.get_set] using congrFun hregs kReg
        rw [hsucc_r] at hr
        have hlt : ltA A r' (succA A r') := ⟨zeroA A, by rw [(basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]⟩
        rw [hr] at hlt; exact pa_lt_irrefl hPA r' hlt
      exact ⟨n', hlive', arithReachPos_of_ne hPA hreach hne⟩

end PositiveStep

section MainVMSoundness

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

private theorem arithRMStep_exists {R P : ℕ} (prog : Program (Fin R) (Fin P)) (s : ArithRMState A R P) :
    ∃ s' : ArithRMState A R P, ArithRMStep A prog s s' := by
  unfold ArithRMStep
  cases prog s.pc with
  | halt => exact ⟨s, rfl⟩
  | jmp tgt => exact ⟨⟨tgt, s.regs⟩, rfl⟩
  | inc k nxt => exact ⟨⟨nxt, fun r => if r = k then succA A (s.regs k) else s.regs r⟩, rfl⟩
  | decNZ k zNxt nzNxt =>
    rcases pa_cases hPA (s.regs k) with hz | ⟨r', hsucc⟩
    · exact ⟨⟨zNxt, s.regs⟩, Or.inl ⟨hz, rfl⟩⟩
    · exact ⟨⟨nzNxt, fun r => if r = k then r' else s.regs r⟩, Or.inr ⟨r', hsucc, rfl⟩⟩

/-- Parametric backward contextual DAG VM soundness inside any `A ⊨ PA`:
if `M` halts from `frameCodeA A hw sitePath ρ s₀ n₀`, then `prog` halts from `s₀`. -/
theorem arith_rmHalts_of_haltsFrom {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : Program (Fin R) (Fin P)) (sitePath : Fin P → List Bool) (live : Fin P → Bool)
    (ρ : List Bool)
    (hhw : hw.checkArithHW M = true)
    (hsites : ∀ pc : Fin P, hw.checkLiveSite M f prog sitePath live pc = true)
    (s₀ : ArithRMState A R P) (hstart : live s₀.pc = true) (n₀ : A)
    (hhalts : ArithHaltsFrom A M (frameCodeA A hw sitePath ρ s₀ n₀)) :
    ArithRMHalts A prog s₀ := by
  rcases hhalts with ⟨z_halt, ⟨k, a, b, hhalt_tr⟩, hq_halt⟩
  let FrameRel : A → A → Prop := fun u z =>
    ∃ (s : ArithRMState A R P) (n : A),
      live s.pc = true ∧ u = encodeRMStateA A s ∧ z = frameCodeA A hw sitePath ρ s n
  have hFrameRel_def : Definable2 A FrameRel := by
    let gReg : Fin R → A → A := fun r u => unpackFinA A R (cSndA A u) r
    have hgReg : ∀ r : Fin R, DefinableFun1 A (gReg r) := fun r =>
      DefinableFun1.comp (f := fun z => unpackFinA A R z r)
        (pa_definableFun1_unpackFinA hPA r) (pa_definableFun1_cSnd hPA)
    have hfile := pa_definableFun1_fileCode_map hPA (List.finRange R) gReg hgReg
    let winTerm : Fin P → A → A → A := fun pc u n =>
      winCfgA A hw.root (treeWinL hw.winWidth (sitePath pc))
        (!((sitePath pc).headD false)) (hw.homeGuard ++ ρ)
        (onesCodeA A n (mulA A (ofNatA A 4)
          (fileCodeA A ((List.finRange R).map (fun r => gReg r u)) (zeroA A))))
        (zeroA A)
    have hwinTerm : ∀ pc : Fin P, DefinableFun2 A (winTerm pc) := fun pc => by
      dsimp only [winTerm]; unfold winCfgA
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
    let livePCs : List (Fin P) := (List.finRange P).filter live
    have hchar : ∀ u z : A, FrameRel u z ↔
        iterSndA A R (cSndA A u) = zeroA A ∧
        ∃ pc ∈ livePCs, cFstA A u = ofNatA A pc.val ∧ ∃ n : A, z = winTerm pc u n := by
      intro u z
      constructor
      · rintro ⟨s, n, hlive, rfl, rfl⟩
        have hs := (pa_exists_encodeRMState_iff hPA (encodeRMStateA A s)).mp ⟨s, rfl⟩
        refine ⟨hs.2, s.pc, by simp [livePCs, hlive],
          by simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA], n, ?_⟩
        simp only [winTerm, frameCodeA, winCfgA, listCodeA, List.ofFn_eq_map, gReg,
          encodeRMStateA, cSndA, pa_cUnpair_cPair hPA, pa_unpackFin_packFin hPA]
      · rintro ⟨hsnd, pc, hmem, hpc, n, rfl⟩
        have hlive : live pc = true := by
          simp only [livePCs, List.mem_filter, List.mem_finRange, true_and] at hmem; exact hmem
        have hpack := (pa_packFinA_unpackFinA_iff hPA (cSndA A u)).mpr hsnd
        let s : ArithRMState A R P := ⟨pc, fun r => unpackFinA A R (cSndA A u) r⟩
        refine ⟨s, n, hlive, ?_, ?_⟩
        · unfold encodeRMStateA; rw [← hpc, ← hpack, pa_cPair_cUnpair hPA]
        · simp only [winTerm, frameCodeA, winCfgA, listCodeA, List.ofFn_eq_map, gReg, s]
    refine Definable2.equiv (fun u z => hchar u z) ?_
    have hsnd : Definable2 A (fun u _ => iterSndA A R (cSndA A u) = zeroA A) :=
      Definable2.of_left (Definable1.eq_const_right ((pa_definableFun1_iterSndA hPA R).comp
        (pa_definableFun1_cSnd hPA)))
    refine hsnd.and (definable2_exists_mem livePCs
      (R := fun pc u z => cFstA A u = ofNatA A pc.val ∧ ∃ n, z = winTerm pc u n) (fun pc _ => ?_))
    have hpc : Definable2 A (fun u _ => cFstA A u = ofNatA A pc.val) :=
      Definable2.of_left (Definable1.eq_const_right (pa_definableFun1_cFst hPA))
    refine hpc.and (Definable2.of_pair hPA (p := fun u z => ∃ n, z = winTerm pc u n)
      (Definable1.ex ?_))
    exact Definable2.eq_fun2
      (DefinableFun2.comp_left (pa_definableFun1_cSnd hPA))
      (DefinableFun2.app2 (g := winTerm pc) (hwinTerm pc)
        (DefinableFun2.comp_left (pa_definableFun1_cFst hPA))
        DefinableFun2.snd)
  let P_sound : A → Prop := fun d =>
    ∀ w : A, addA A (cFstA A w) d = k →
      FrameRel (cSndA A w) (betaA A a b (cFstA A w)) →
      ArithRMHaltsCode A prog (cSndA A w)
  have hP_def : Definable1 A P_sound := by
    refine Definable1.all ?_
    have fi := pa_definableFun1_cFst hPA
    have fu := pa_definableFun1_cSnd hPA
    have hbeta1 : DefinableFun1 A (fun w => betaA A a b (cFstA A w)) :=
      (DefinableFun1.beta hPA a b).comp fi
    have h1 : Definable2 A (fun d w => addA A (cFstA A w) d = k) :=
      Definable2.eq_fun2
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.comp_right fi) DefinableFun2.fst)
        (DefinableFun2.const k)
    have h2 : Definable2 A (fun _ w => FrameRel (cSndA A w) (betaA A a b (cFstA A w))) :=
      Definable2.of_right (Definable1.comp2 hFrameRel_def fu hbeta1)
    have h3 : Definable2 A (fun _ w => ArithRMHaltsCode A prog (cSndA A w)) :=
      Definable2.of_right (Definable1.comp_fun (pa_definable1_arithRMHaltsCode hPA prog) fu)
    exact h1.imp (h2.imp h3)
  have hall : ∀ d : A, P_sound d := by
    refine pa_strong_induction hPA (P := P_sound) hP_def ?_
    rintro d ih w hid ⟨s, n, hlive, hu_eq, hz_eq⟩
    rw [hu_eq]
    by_cases hhp : prog s.pc = .halt
    · exact ⟨s, rfl, arithRMHalts_refl hPA prog s hhp⟩
    · rcases arithRMStep_exists hPA prog s with ⟨s', hstep⟩
      rcases arith_rmStep_sound_pos hPA M hw f prog sitePath live ρ
          hhw hsites hlive hhp hstep n with ⟨n', hlive', hreach⟩
      rw [← hz_eq] at hreach
      have hz'_live : cFstA A (frameCodeA A hw sitePath ρ s' n') ≠ zeroA A := by
        unfold frameCodeA winCfgA
        simp only [cFstA, pa_cUnpair_cPair hPA]
        exact pa_ofNat_succ_ne_zero hPA hw.root.val
      rcases arithReachesA_advance_pos hPA hhalt_tr hq_halt hid hreach hz'_live with
        ⟨m, d', hid', hbm, hd'_lt⟩
      let w' := cPairA A (addA A (cFstA A w) m) (encodeRMStateA A s')
      have hw'1 : cFstA A w' = addA A (cFstA A w) m := by simp [w', cFstA, pa_cUnpair_cPair hPA]
      have hw'2 : cSndA A w' = encodeRMStateA A s' := by simp [w', cSndA, pa_cUnpair_cPair hPA]
      rcases ih d' hd'_lt w' (by rwa [hw'1])
        (by rw [hw'1, hw'2]; exact ⟨s', n', hlive', rfl, hbm⟩) with
        ⟨s'', hs''_eq, hh'⟩
      rw [hw'2] at hs''_eq
      rw [← pa_encodeRMState_inj hPA hs''_eq] at hh'
      exact ⟨s, rfl, arithRMHalts_of_step hPA prog hstep hh'⟩
  let w0 := cPairA A (zeroA A) (encodeRMStateA A s₀)
  have hw0_1 : cFstA A w0 = zeroA A := by simp [w0, cFstA, pa_cUnpair_cPair hPA]
  have hw0_2 : cSndA A w0 = encodeRMStateA A s₀ := by simp [w0, cSndA, pa_cUnpair_cPair hPA]
  rcases hall k w0 (by rw [hw0_1, pa_zero_add hPA])
      (by rw [hw0_1, hw0_2, hhalt_tr.1]; exact ⟨s₀, n₀, hstart, rfl, rfl⟩) with ⟨s0', hs0eq, hh0⟩
  rw [hw0_2] at hs0eq
  rw [pa_encodeRMState_inj hPA hs0eq]
  exact hh0

end MainVMSoundness

end OpenTuring.RegisterMachine.UnaryDecoder
