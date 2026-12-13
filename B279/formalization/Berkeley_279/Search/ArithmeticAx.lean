/- Adapted from Cryptids Zf173 CEnumSimArith at the pinned vendor revision.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see the vendor licenses.
-/
module
public import OpenTuring.Calculus.CGB2.AxiomProgram.Arithmetic
public import Berkeley_279.Search.ArithmeticMacros
public import Berkeley_279.Search.AxiomTokens

@[expose] public section
open OpenTuring.Calculus.CGB2
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Berkeley_279.Search.ArithmeticTree
open OpenTuring.Calculus.CGB2
open FirstOrder FirstOrder.Language
open OpenTuring.RegisterMachine (ProgramTree DAGPrim)
open OpenTuring.RegisterMachine.ModelTree
open OpenTuring.Arithmetic.Model
open Berkeley_279.Search.TreeData

open OpenTuring.Calculus.CGB2.AxiomProgram Berkeley_279.Search.AxiomTokens

section AxSymArith
abbrev AxSymA (A : Type) := AxState A

noncomputable def AxSymA.toRegs {A : Type} [L_arith.Structure A] (s : AxSymA A) :
    Fin registerCount → A :=
  registers s.np s.t ((List.foldr (pairC A)) s.w0 s.stk) s.a s.d s.h s.s1 s.s2 s.pl

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem axSymStepNormA_runs (a : AxAtom) (s s' : AxSymA A)
    (h : axSymStepNormA s a = some s') :
    match a with
    | .inc1 => SubExecA registerDAG (fun _ => .halt) A registerNode_52 s.toRegs .norm s'.toRegs
    | .p0 => SubExecA registerDAG (fun _ => .halt) A registerNode_59 s.toRegs .norm s'.toRegs
    | .ph => SubExecA registerDAG (fun _ => .halt) A registerNode_63 s.toRegs .norm s'.toRegs
    | .pd => SubExecA registerDAG (fun _ => .halt) A registerNode_69 s.toRegs .norm s'.toRegs
    | .pa => SubExecA registerDAG (fun _ => .halt) A registerNode_83 s.toRegs .norm s'.toRegs
    | .opI => SubExecA registerDAG (fun _ => .halt) A registerNode_75 s.toRegs .norm s'.toRegs
    | .unpH => SubExecA registerDAG (fun _ => .halt) A registerNode_79 s.toRegs .norm s'.toRegs
    | .a7Head => SubExecA registerDAG (fun _ => .halt) A registerNode_86 s.toRegs .norm s'.toRegs
    | .aToT => SubExecA registerDAG (fun _ => .halt) A registerNode_141 s.toRegs .norm s'.toRegs
    | .gate => True := by
  cases a
  · simp only [axSymStepNormA, stepNormal, modelAxOps, Option.some.injEq] at h; subst h
    dsimp only [AxSymA.toRegs]
    dsimp only [Berkeley_279.Search.registers]
    rw [show addA A s.t (ofNatA A 1) = succA A s.t from by
          rw [show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero],
        ← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .top ⟨s.np, s.t, ((List.foldr (pairC A)) s.w0 s.stk), s.a, s.d, s.h, s.s1, s.s2, s.pl⟩ (succA A s.t))]
    exact subExecA_inc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA ⟨1, by decide⟩ _
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormA, stepNormal, modelAxOps] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact dagNd_59_runsA hPA np t ((List.foldr (pairC A)) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormA, stepNormal, modelAxOps] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact dagNd_63_runsA hPA np t ((List.foldr (pairC A)) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormA, stepNormal, modelAxOps] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact dagNd_69_runsA hPA np t ((List.foldr (pairC A)) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormA, stepNormal, modelAxOps] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact dagNd_83_runsA hPA np t ((List.foldr (pairC A)) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormA, stepNormal, modelAxOps] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    cases stk with
    | nil => cases h
    | cons top rest =>
      simp only [Option.some.injEq] at h; subst h
      simpa only [AxSymA.toRegs, List.foldr_cons, List.foldr_nil, pa_fstC_pairC hPA, pa_sndC_pairC hPA] using
        dagNd_75_runsA hPA np t (pairC A top ((List.foldr (pairC A)) w0 rest)) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormA, stepNormal, modelAxOps] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact dagNd_79_runsA hPA np t ((List.foldr (pairC A)) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormA, stepNormal, modelAxOps] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact dagNd_86_runsA hPA np t ((List.foldr (pairC A)) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    by_cases hss : s1 = zeroA A ∧ s2 = zeroA A
    · have h0_eq : some (AxState.mk np t stk w0 (zeroA A) d h0 a0 a0 pl) = some s' :=
        Eq.trans (ite_eq_left hss).symm h
      rcases Option.some.inj h0_eq with rfl
      rcases hss with ⟨rfl, rfl⟩
      simpa only [AxSymA.toRegs, pa_zero_add hPA] using
        dagNd_141_runsA hPA np t ((List.foldr (pairC A)) w0 stk) d h0 pl a0 (zeroA A) (zeroA A)
    · exact absurd (Eq.trans (ite_eq_right hss).symm h) (by simp)
  · cases h

private theorem parseAxAtoms_soundA (t : OpenTuring.RegisterMachine.ProgramTree registerCount) :
    ∀ (xs : List AxAtom) (s s' : AxSymA A) (ex : ProgramTree.Exit),
      parseAxAtoms t = some xs →
      axSymExecA xs s = some (ex, s') →
      SubExecA registerDAG (fun _ => .halt) A t (AxSymA.toRegs s) ex (AxSymA.toRegs s') := by
  intro xs s s' ex parsed ran
  exact @parse_sound A (Classical.decEq A) (modelAxOps A) _ atomTree
    (fun t x e y => SubExecA registerDAG (fun _ => .halt) A t (AxSymA.toRegs x) e (AxSymA.toRegs y))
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
          dagNd_148_runsA hPA np t0 ((List.foldr (pairC A)) w0 stk) d h0 s1 pl
      · rw [ite_eq_right hok] at gate; cases gate)
    (subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA) (subExecA_nodeSeqBrk (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (by decide : 0 < 1)) t xs s s' ex parsed ran

open Classical in
theorem dagNd_164_runsA (np t w a d h pl : A) :
    let p1 := unpairC A pl
    let p2 := unpairC A p1.2
    let d2 := addA A d p2.1
    let h2 := addA A h p1.1
    let mem' := ((stepCommand (arithmeticOperations A) ⟨[]⟩) (.ax a p2.1 p1.1) ⟨t, w, d, h⟩).getD ⟨zeroA A, zeroA A, zeroA A,
      zeroA A⟩
    SubExecA registerDAG (fun _ => .halt) A registerNode_164 (registers np t w a d h (zeroA A) (zeroA A) pl)
      (if a = d2 then .norm else .brk 1)
      (registers np (if a = h2 then zeroA A else cAxGSwA A a d2 h2) mem'.w (zeroA A)
        (zeroA A) (zeroA A) (zeroA A) (zeroA A) p2.2) := by
  have hex := execute_gate hPA np t w a d h pl
  have hd := parseAxAtoms_soundA hPA registerNode_164 axTokensGate _ _ _
    parseAxAtoms_registerNode_164 hex
  simpa [AxSymA.toRegs, List.foldr_cons, List.foldr_nil, stepCommand, shiftMemory, axOutput] using hd

theorem dagNd_168_runsA (np t w d h pl : A) :
    let p := unpairC A pl
    let mem' := ((stepCommand (arithmeticOperations A) ⟨[]⟩) (.mp p.1) ⟨t, w, d, h⟩).getD ⟨zeroA A, zeroA A, zeroA A, zeroA A⟩
    SubExecA registerDAG (fun _ => .halt) A registerNode_168 (registers np t w (zeroA A) d h (zeroA A) (zeroA A) pl) .norm
      (registers np mem'.t mem'.w (zeroA A) mem'.d mem'.h (zeroA A) (zeroA A) p.2) := by
  set x := fstC A pl
  set pl' := sndC A pl
  have h93 := dagNd_86_runsA hPA np t w (zeroA A) d h pl
  have h53 := dagNd_54_runsA hPA np w (zeroA A) (addA A d x) h (zeroA A) pl'
    (cISwA A t (addA A d x)) (zeroA A)
  rw [pa_zero_add hPA] at h53
  have h11 := dagNd_11_runsA hPA np (zeroA A) w (zeroA A) (addA A d x) h
    (cISwA A t (addA A d x)) (zeroA A) pl'
  dsimp only [stepCommand, shiftMemory, axOutput, fstC, sndC]
  by_cases heq : h = cISwA A t (addA A d x)
  · dsimp only [x, fstC] at heq
    rw [ite_eq_left heq]
    exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h93 (subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h53
      (subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (h11.1 heq)
        (dagNd_69_runsA hPA np (zeroA A) w (zeroA A) (addA A d x) (zeroA A) pl')))
  · dsimp only [x, fstC] at heq
    rw [ite_eq_right heq]
    exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h93
      (subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h53 (subExecA_nodeLeftBrk1 (root := registerDAG) (h11.2 heq)))

theorem dagNd_173_runsA (np t w d h pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_173 (registers np t w (zeroA A) d h (zeroA A) (zeroA A) pl) .norm
      (registers np h w (zeroA A) d (addA A t h) (zeroA A) (zeroA A) pl) := by
  have h53 := dagNd_54_runsA hPA np w (zeroA A) d h (zeroA A) pl t (zeroA A)
  have h69 := dagNd_62_runsA hPA np (zeroA A) w (zeroA A) d h t pl
  rw [pa_zero_add hPA] at h53 h69
  exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h53 h69

noncomputable def storeToRegsA (A : Type) [L_arith.Structure A] (st : EnumeratorState A) :
    Fin registerCount → A :=
  registers st.np st.mem.t st.mem.w (zeroA A) st.mem.d st.mem.h (zeroA A) (zeroA A) st.pl


end AxSymArith

end Berkeley_279.Search.ArithmeticTree
