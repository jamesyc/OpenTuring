/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import ZF171.Internal.RecordDAGArithmetic
public import ZF171.Enumeration.AxiomTokens
public import OpenTuring.Calculus.CGB2.AxiomProgram.Arithmetic

/-! Symbolic replay of the enumerator axiom table. -/

@[expose] public section

namespace ZF171.Internal
open OpenTuring.Arithmetic.Model OpenTuring.RegisterMachine.ModelReachability OpenTuring.FirstOrder
open OpenTuring.Calculus.CGB2

open OpenTuring.RegisterMachine (ProgramTree)
open ZF171.VM.TreeData

open FirstOrder FirstOrder.Language

open ZF171.Enumeration ZF171.Enumeration.AxiomTokens OpenTuring.Calculus.CGB2.AxiomProgram

section AxSymArith

private abbrev AxSymA (A : Type) := AxState A

private noncomputable def AxSymA.toRegs {A : Type} [L_arith.Structure A] (s : AxSymA A) :
    Fin registerCount → A :=
  ZF171.VM.registers s.np s.t ((List.foldr (pairC A)) s.w0 s.stk) s.a s.d s.h s.s1 s.s2 s.pl

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

private theorem axSymStepNormA_runs (a : AxAtom) (s s' : AxSymA A)
    (h : axSymStepNormA s a = some s') :
    match a with
    | .inc1 => SubExecA A registerNode_52 (AxSymA.toRegs s) .norm (AxSymA.toRegs s')
    | .p0 => SubExecA A registerNode_59 (AxSymA.toRegs s) .norm (AxSymA.toRegs s')
    | .ph => SubExecA A registerNode_63 (AxSymA.toRegs s) .norm (AxSymA.toRegs s')
    | .pd => SubExecA A registerNode_69 (AxSymA.toRegs s) .norm (AxSymA.toRegs s')
    | .pa => SubExecA A registerNode_83 (AxSymA.toRegs s) .norm (AxSymA.toRegs s')
    | .opI => SubExecA A registerNode_75 (AxSymA.toRegs s) .norm (AxSymA.toRegs s')
    | .unpH => SubExecA A registerNode_79 (AxSymA.toRegs s) .norm (AxSymA.toRegs s')
    | .a7Head => SubExecA A registerNode_86 (AxSymA.toRegs s) .norm (AxSymA.toRegs s')
    | .aToT => SubExecA A registerNode_141 (AxSymA.toRegs s) .norm (AxSymA.toRegs s')
    | .gate => True := by
  cases a
  · simp only [stepNormal, Option.some.injEq] at h; subst h
    dsimp only [AxSymA.toRegs]
    dsimp only [ZF171.VM.registers]
    rw [show addA A s.t (ofNatA A 1) = succA A s.t from by
          rw [show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero],
        ← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨s.np, s.t, ((List.foldr (pairC A)) s.w0 s.stk), s.a, s.d, s.h, s.s1, s.s2, s.pl⟩ (succA A s.t))]
    exact subExecA_inc hPA ⟨1, by decide⟩ _
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_59_runsA hPA np t ((List.foldr (pairC A)) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_63_runsA hPA np t ((List.foldr (pairC A)) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_69_runsA hPA np t ((List.foldr (pairC A)) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_83_runsA hPA np t ((List.foldr (pairC A)) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    cases stk with
    | nil => cases h
    | cons top rest =>
      simp only [Option.some.injEq] at h; subst h
      simpa only [AxSymA.toRegs, List.foldr_cons, List.foldr_nil, pa_fstC_pairC hPA, pa_sndC_pairC hPA] using
        registerNode_75_runsA hPA np t (pairC A top ((List.foldr (pairC A)) w0 rest)) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_79_runsA hPA np t ((List.foldr (pairC A)) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_86_runsA hPA np t ((List.foldr (pairC A)) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    by_cases hss : s1 = zeroA A ∧ s2 = zeroA A
    · have h0_eq : some (AxState.mk np t stk w0 (zeroA A) d h0 a0 a0 pl) = some s' :=
        Eq.trans (ite_eq_left hss).symm h
      rcases Option.some.inj h0_eq with rfl
      rcases hss with ⟨rfl, rfl⟩
      simpa only [AxSymA.toRegs, pa_zero_add hPA] using
        registerNode_141_runsA hPA np t ((List.foldr (pairC A)) w0 stk) d h0 pl a0 (zeroA A) (zeroA A)
    · exact absurd (Eq.trans (ite_eq_right hss).symm h) (by simp)
  · cases h

private theorem parseAxAtoms_soundA (t : OpenTuring.RegisterMachine.ProgramTree registerCount) :
    ∀ (xs : List AxAtom) (s s' : AxSymA A) (ex : ProgramTree.Exit),
      parseAxAtoms t = some xs →
      axSymExecA xs s = some (ex, s') →
      SubExecA A t (AxSymA.toRegs s) ex (AxSymA.toRegs s') := by
  intro xs s s' ex parsed ran
  exact @parse_sound A (Classical.decEq A) (modelAxOps A) _ atomTree
    (fun t x e y => SubExecA A t (AxSymA.toRegs x) e (AxSymA.toRegs y))
    (fun {atom x y} live step => by
      cases atom <;> first | contradiction | exact axSymStepNormA_runs hPA _ x y step)
    (fun {initial next exit} gate => by
      rcases initial with ⟨np, t0, stk, w0, sa, d, h0, s1, s2, pl⟩
      simp only [execute] at gate
      by_cases hok : sa = zeroA A ∧ s1 = s2
      · rw [ite_eq_left hok] at gate
        rcases hok with ⟨rfl, hs⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at gate
        rcases gate with ⟨rfl, rfl⟩
        subst hs
        simpa only [atomTree, AxSymA.toRegs] using
          registerNode_148_runsA hPA np t0 ((List.foldr (pairC A)) w0 stk) d h0 s1 pl
      · rw [ite_eq_right hok] at gate; cases gate)
    (subExecA_nodeSeqNorm hPA) (subExecA_nodeSeqBrk hPA (by decide : 0 < 1)) t xs s s' ex parsed ran

open Classical in
theorem registerNode_164_runsA (np t w a d h pl : A) :
    let p1 := unpairC A pl
    let p2 := unpairC A p1.2
    let d2 := addA A d p2.1
    let h2 := addA A h p1.1
    let mem' := (stepCommand (arithmeticOperations A) ⟨[]⟩ (.ax a p2.1 p1.1) ⟨t, w, d, h⟩).getD ⟨zeroA A, zeroA A, zeroA A,
      zeroA A⟩
    SubExecA A registerNode_164 (ZF171.VM.registers np t w a d h (zeroA A) (zeroA A) pl)
      (if a = d2 then .norm else .brk 1)
      (ZF171.VM.registers np (if a = h2 then zeroA A else cAxGSwA A a d2 h2) mem'.w (zeroA A)
        (zeroA A) (zeroA A) (zeroA A) (zeroA A) p2.2) := by
  have hex := execute_gate hPA np t w a d h pl
  have hd := parseAxAtoms_soundA hPA registerNode_164 axTokensGate _ _ _
    parseAxAtoms_registerNode_164 hex
  simpa [AxSymA.toRegs, List.foldr_cons, List.foldr_nil, stepCommand, arithmeticOperations, axOutput] using hd

theorem registerNode_168_runsA (np t w d h pl : A) :
    let p := unpairC A pl
    let mem' := (stepCommand (arithmeticOperations A) ⟨[]⟩ (.mp p.1) ⟨t, w, d, h⟩).getD ⟨zeroA A, zeroA A, zeroA A, zeroA A⟩
    SubExecA A registerNode_168 (ZF171.VM.registers np t w (zeroA A) d h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np mem'.t mem'.w (zeroA A) mem'.d mem'.h (zeroA A) (zeroA A) p.2) := by
  set x := fstC A pl
  set pl' := sndC A pl
  have h93 := registerNode_86_runsA hPA np t w (zeroA A) d h pl
  have h53 := registerNode_54_runsA hPA np w (zeroA A) (addA A d x) h (zeroA A) pl'
    (cISwA A t (addA A d x)) (zeroA A)
  rw [pa_zero_add hPA] at h53
  have h11 := registerNode_11_runsA hPA np (zeroA A) w (zeroA A) (addA A d x) h
    (cISwA A t (addA A d x)) (zeroA A) pl'
  by_cases heq : h = cISwA A t (addA A d x)
  · have h11' := h11.1 heq
    have h176 : SubExecA A registerNode_166
        (ZF171.VM.registers np (zeroA A) w (zeroA A) (addA A d x) h (cISwA A t (addA A d x))
          (zeroA A) pl') .norm
        (ZF171.VM.registers np (addA A d x) (pairC A (zeroA A) w) (zeroA A) (addA A d x)
          (zeroA A) (zeroA A) (zeroA A) pl') :=
      subExecA_nodeSeqNorm hPA h11' (registerNode_69_runsA hPA np (zeroA A) w (zeroA A) (addA A d x)
        (zeroA A) pl')
    have h177 : SubExecA A registerNode_167
        (ZF171.VM.registers np (cISwA A t (addA A d x)) w (zeroA A) (addA A d x) h (zeroA A)
          (zeroA A) pl') .norm
        (ZF171.VM.registers np (addA A d x) (pairC A (zeroA A) w) (zeroA A) (addA A d x)
          (zeroA A) (zeroA A) (zeroA A) pl') :=
      subExecA_nodeSeqNorm hPA h53 h176
    have h178 : SubExecA A registerNode_168 (ZF171.VM.registers np t w (zeroA A) d h (zeroA A) (zeroA A) pl) .norm
        (ZF171.VM.registers np (addA A d x) (pairC A (zeroA A) w) (zeroA A) (addA A d x)
          (zeroA A) (zeroA A) (zeroA A) pl') :=
      subExecA_nodeSeqNorm hPA h93 h177
    dsimp only [x, pl', fstC, sndC] at heq
    dsimp only [stepCommand, arithmeticOperations, fstC, sndC]
    rw [ite_eq_left heq]
    exact h178
  · have h11' := h11.2 heq
    have h176 : SubExecA A registerNode_166
        (ZF171.VM.registers np (zeroA A) w (zeroA A) (addA A d x) h (cISwA A t (addA A d x))
          (zeroA A) pl') .norm
        (ZF171.VM.registers np (zeroA A) w (zeroA A) (addA A d x) (zeroA A) (zeroA A) (zeroA A) pl') :=
      subExecA_nodeLeftBrk1 h11'
    have h177 : SubExecA A registerNode_167
        (ZF171.VM.registers np (cISwA A t (addA A d x)) w (zeroA A) (addA A d x) h (zeroA A)
          (zeroA A) pl') .norm
        (ZF171.VM.registers np (zeroA A) w (zeroA A) (addA A d x) (zeroA A) (zeroA A) (zeroA A) pl') :=
      subExecA_nodeSeqNorm hPA h53 h176
    have h178 : SubExecA A registerNode_168 (ZF171.VM.registers np t w (zeroA A) d h (zeroA A) (zeroA A) pl) .norm
        (ZF171.VM.registers np (zeroA A) w (zeroA A) (addA A d x) (zeroA A) (zeroA A) (zeroA A) pl') :=
      subExecA_nodeSeqNorm hPA h93 h177
    dsimp only [x, pl', fstC, sndC] at heq
    dsimp only [stepCommand, arithmeticOperations, fstC, sndC]
    rw [ite_eq_right heq]
    exact h178

theorem registerNode_173_runsA (np t w d h pl : A) :
    SubExecA A registerNode_173 (ZF171.VM.registers np t w (zeroA A) d h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np h w (zeroA A) d (addA A t h) (zeroA A) (zeroA A) pl) := by
  have h53 := registerNode_54_runsA hPA np w (zeroA A) d h (zeroA A) pl t (zeroA A)
  have h69 := registerNode_62_runsA hPA np (zeroA A) w (zeroA A) d h t pl
  rw [pa_zero_add hPA] at h53 h69
  exact subExecA_nodeSeqNorm hPA h53 h69

end AxSymArith

end ZF171.Internal
