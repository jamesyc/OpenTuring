/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.RegisterMachine.ModelTree.Cantor

public import ZF171.Internal.RecordDAGExecution
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Completeness

/-! Arithmetic execution of ZF171 enumerator fragments. -/

@[expose] public section

namespace ZF171.Internal
open OpenTuring.Arithmetic.Model OpenTuring.RegisterMachine.ModelReachability OpenTuring.FirstOrder
open OpenTuring.Calculus.CGB2

open OpenTuring.RegisterMachine (ProgramTree)
open ZF171.VM.TreeData

open _root_.FirstOrder _root_.FirstOrder.Language

section RecordDAGA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in
noncomputable def mkRegsCodeA (A : Type) [L_arith.Structure A] (np t w a d h s1 s2 pl : A) : A :=
  cPairA A np (cPairA A t (cPairA A w (cPairA A a (cPairA A d (cPairA A h
    (cPairA A s1 (cPairA A s2 (cPairA A pl (zeroA A)))))))))

omit hPA in
theorem packFinA_mkRegsA (np t w a d h s1 s2 pl : A) :
    packFinA A (ZF171.VM.registers np t w a d h s1 s2 pl) = mkRegsCodeA A np t w a d h s1 s2 pl := rfl

omit hPA in
def SubReachesRegsA (A : Type) [L_arith.Structure A] (k₀ tgt : Fin registerDAG.size)
    (r₀ r₁ : Fin registerCount → A) : Prop :=
  ArithRMReachesExistsCode A ((registerDAG.programWithFallback id (fun _ => .halt)))
    (cPairA A (ofNatA A k₀.val) (packFinA A r₀))
    (cPairA A (ofNatA A tgt.val) (packFinA A r₁))

theorem subReachesRegsA_iff {k₀ tgt : Fin registerDAG.size} {r₀ r₁ : Fin registerCount → A} :
    SubReachesRegsA A k₀ tgt r₀ r₁ ↔
      ∃ len a b : A, ArithRMReaches A ((registerDAG.programWithFallback id (fun _ => .halt))) len a b ⟨k₀, r₀⟩ ⟨tgt, r₁⟩ :=
  OpenTuring.RegisterMachine.ModelTree.Loops.reach_iff (root := registerDAG) (fallback := fun _ => .halt) hPA

theorem subReachesRegsA_trans {k₀ k₁ k₂ : Fin registerDAG.size} {r₀ r₁ r₂ : Fin registerCount → A}
    (h1 : SubReachesRegsA A k₀ k₁ r₀ r₁) (h2 : SubReachesRegsA A k₁ k₂ r₁ r₂) :
    SubReachesRegsA A k₀ k₂ r₀ r₂ :=
  OpenTuring.RegisterMachine.ModelTree.Loops.join (root := registerDAG) (fallback := fun _ => .halt) hPA h1 h2

theorem subReachesRegsA_of_subExecA {u : OpenTuring.RegisterMachine.ProgramTree registerCount} {ex : ProgramTree.Exit}
    {r₀ r₁ : Fin registerCount → A} (hsub_ex : SubExecA A u r₀ ex r₁)
    {pref : List Bool} {k₀ tgt : Fin registerDAG.size}
    (hsub : ProgramTree.subtree registerDAG pref = some u)
    (hloc : registerDAG.locate pref 0 = some k₀.val)
    (htgt : ProgramTree.exitTarget registerDAG pref ex = some tgt) :
    SubReachesRegsA A k₀ tgt r₀ r₁ :=
  OpenTuring.RegisterMachine.ModelTree.Loops.at_exit (root := registerDAG) (fallback := fun _ => .halt) hPA hsub_ex hsub hloc htgt

private theorem pa_definable1_subReachesRegsA (k₀ tgt : Fin registerDAG.size)
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 g0 g1 g2 g3 g4 g5 g6 g7 g8 : A → A}
    (hf0 : DefinableFun1 A f0) (hf1 : DefinableFun1 A f1) (hf2 : DefinableFun1 A f2)
    (hf3 : DefinableFun1 A f3) (hf4 : DefinableFun1 A f4) (hf5 : DefinableFun1 A f5)
    (hf6 : DefinableFun1 A f6) (hf7 : DefinableFun1 A f7) (hf8 : DefinableFun1 A f8)
    (hg0 : DefinableFun1 A g0) (hg1 : DefinableFun1 A g1) (hg2 : DefinableFun1 A g2)
    (hg3 : DefinableFun1 A g3) (hg4 : DefinableFun1 A g4) (hg5 : DefinableFun1 A g5)
    (hg6 : DefinableFun1 A g6) (hg7 : DefinableFun1 A g7) (hg8 : DefinableFun1 A g8) :
    Definable1 A (fun x => SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers (f0 x) (f1 x) (f2 x) (f3 x) (f4 x) (f5 x) (f6 x) (f7 x) (f8 x))
      (ZF171.VM.registers (g0 x) (g1 x) (g2 x) (g3 x) (g4 x) (g5 x) (g6 x) (g7 x) (g8 x))) := by
  have hmc0 : DefinableFun1 A (fun x => cPairA A (ofNatA A k₀.val)
      (mkRegsCodeA A (f0 x) (f1 x) (f2 x) (f3 x) (f4 x) (f5 x) (f6 x) (f7 x) (f8 x))) :=
    DefinableFun1.app2 (pa_definableFun2_cPair hPA) (DefinableFun1.const _)
      (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hf0 (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hf1
        (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hf2 (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hf3
          (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hf4 (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hf5
            (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hf6 (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hf7
              (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hf8 (DefinableFun1.const (zeroA A)))))))))))
  have hmc1 : DefinableFun1 A (fun x => cPairA A (ofNatA A tgt.val)
      (mkRegsCodeA A (g0 x) (g1 x) (g2 x) (g3 x) (g4 x) (g5 x) (g6 x) (g7 x) (g8 x))) :=
    DefinableFun1.app2 (pa_definableFun2_cPair hPA) (DefinableFun1.const _)
      (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hg0 (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hg1
        (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hg2 (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hg3
          (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hg4 (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hg5
            (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hg6 (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hg7
              (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hg8 (DefinableFun1.const (zeroA A)))))))))))
  refine Definable1.equiv (fun x => ?_)
    (Definable1.comp2 (pa_definable2_arithRMReachesExists hPA ((registerDAG.programWithFallback id (fun _ => .halt)))) hmc0 hmc1)
  simp only [SubReachesRegsA, packFinA_mkRegsA]

omit hPA in
private theorem pa_definableFun1_add_f {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => addA A (f x) (g x)) :=
  DefinableFun1.app2 DefinableFun2.add hf hg

private theorem pa_definable1_all' {P : A → A → Prop}
    (hP : Definable1 A (fun u => P (cFstA A u) (cSndA A u))) :
    Definable1 A (fun x => ∀ y : A, P x y) :=
  Definable1.all (Definable2.of_pair hPA hP)

-- `registerNode_3 .. registerNode_11`: equality test `h = s1`
private theorem registerNode_3_zeroA (np t w a d h s2 pl : A) :
    SubExecA A registerNode_3 (ZF171.VM.registers np t w a d h (zeroA A) s2 pl) .norm
      (ZF171.VM.registers np t w a d h (zeroA A) s2 pl) :=
  subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨6, by decide⟩ rfl)

private theorem registerNode_3_succA (np t w a d h v s2 pl : A) :
    SubExecA A registerNode_3 (ZF171.VM.registers np t w a d h (succA A v) s2 pl) (.cont 1)
      (ZF171.VM.registers np t w a d h v s2 pl) := by
  have hdec : SubExecA A registerNode_1 (ZF171.VM.registers np t w a d h (succA A v) s2 pl) .norm
      (ZF171.VM.registers np t w a d h v s2 pl) := by
    dsimp only [ZF171.VM.registers]
    rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨np, t, w, a, d, h, (succA A v), s2, pl⟩ v)]
    exact subExecA_decSucc hPA rfl
  exact subExecA_nodeSeqContEsc hPA hdec (subExecA_continueTo hPA 2 _)

private theorem registerNode_5_zeroA (np t w a d h s2 pl : A) :
    SubExecA A registerNode_5 (ZF171.VM.registers np t w a d h (zeroA A) s2 pl) (.brk 1)
      (ZF171.VM.registers np t w a d h (zeroA A) s2 pl) :=
  subExecA_nodeSeqBrk hPA (by decide) (registerNode_3_zeroA hPA np t w a d h s2 pl)
    (subExecA_breakTo hPA 1 _)

private theorem registerNode_5_succA (np t w a d h v s2 pl : A) :
    SubExecA A registerNode_5 (ZF171.VM.registers np t w a d h (succA A v) s2 pl) (.cont 1)
      (ZF171.VM.registers np t w a d h v s2 pl) :=
  subExecA_nodeLeftCont (by decide) (registerNode_3_succA hPA np t w a d h v s2 pl)

private theorem registerNode_6_runsA (np t w a d s2 pl : A) :
    ∀ h s1 : A,
      (h = s1 → SubExecA A registerNode_6 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
        (ZF171.VM.registers np t w a d (zeroA A) (zeroA A) s2 pl)) ∧
      (h ≠ s1 →
        (∃ h' : A, SubExecA A registerNode_6 (ZF171.VM.registers np t w a d h s1 s2 pl) (.brk 1)
          (ZF171.VM.registers np t w a d h' (zeroA A) s2 pl)) ∨
        (∃ s1' : A, ltA A (zeroA A) s1' ∧
          SubExecA A registerNode_6 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
            (ZF171.VM.registers np t w a d (zeroA A) s1' s2 pl))) := by
  intro h s1
  have heq_case : ∀ n : A, SubExecA A registerNode_6 (ZF171.VM.registers np t w a d n n s2 pl) .norm
      (ZF171.VM.registers np t w a d (zeroA A) (zeroA A) s2 pl) := by
    intro n pref k₀ hsub hloc tgt htgt
    rw [← subReachesRegsA_iff hPA]
    have hP : Definable1 A (fun n => SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t w a d n n s2 pl) (ZF171.VM.registers np t w a d (zeroA A) (zeroA A) s2 pl)) :=
      pa_definable1_subReachesRegsA hPA k₀ tgt
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
          (DefinableFun1.const a)
        (DefinableFun1.const d) DefinableFun1.id DefinableFun1.id
        (DefinableFun1.const s2) (DefinableFun1.const pl)
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
          (DefinableFun1.const a)
        (DefinableFun1.const d) (DefinableFun1.const (zeroA A)) (DefinableFun1.const (zeroA A))
        (DefinableFun1.const s2) (DefinableFun1.const pl)
    refine (Definable1.induction hPA hP ?_ ?_) n
    · exact subReachesRegsA_of_subExecA hPA
        (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨5, by decide⟩ rfl)) hsub hloc htgt
    · intro m ih
      have hdec5 : SubExecA A registerNode_0 (ZF171.VM.registers np t w a d (succA A m) (succA A m) s2 pl) .norm
          (ZF171.VM.registers np t w a d m (succA A m) s2 pl) := by
        dsimp only [ZF171.VM.registers]
        rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .hypothesis ⟨np, t, w, a, d, (succA A m), (succA A m), s2, pl⟩ m)]
        exact subExecA_decSucc hPA rfl
      have h5 := registerNode_5_succA hPA np t w a d m m s2 pl
      rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
        ⟨rPC, hrLoc, _, hrTgt⟩
      have h1 := subReachesRegsA_of_subExecA hPA hdec5
        (ProgramTree.subtree_append_node registerDAG registerNode_0 registerNode_5 4 pref hsub).1
        (ProgramTree.locate_subtree_node registerDAG registerNode_0 registerNode_5 4 pref 0 k₀.val hsub hloc).1 hrTgt
      have h2 := subReachesRegsA_of_subExecA hPA h5
        (ProgramTree.subtree_append_node registerDAG registerNode_0 registerNode_5 4 pref hsub).2 hrLoc
        (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
      exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih)
  have hlt_case : ∀ n d1 : A, ltA A (zeroA A) d1 →
      SubExecA A registerNode_6 (ZF171.VM.registers np t w a d n (addA A n d1) s2 pl) .norm
        (ZF171.VM.registers np t w a d (zeroA A) d1 s2 pl) := by
    intro n d1 _ pref k₀ hsub hloc tgt htgt
    rw [← subReachesRegsA_iff hPA]
    have hP : Definable1 A (fun n => SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t w a d n (addA A n d1) s2 pl)
        (ZF171.VM.registers np t w a d (zeroA A) d1 s2 pl)) :=
      pa_definable1_subReachesRegsA hPA k₀ tgt
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
          (DefinableFun1.const a)
        (DefinableFun1.const d) DefinableFun1.id
        (pa_definableFun1_add_f DefinableFun1.id (DefinableFun1.const d1))
        (DefinableFun1.const s2) (DefinableFun1.const pl)
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
          (DefinableFun1.const a)
        (DefinableFun1.const d) (DefinableFun1.const (zeroA A)) (DefinableFun1.const d1)
        (DefinableFun1.const s2) (DefinableFun1.const pl)
    refine (Definable1.induction hPA hP ?_ ?_) n
    · rw [pa_zero_add hPA]
      exact subReachesRegsA_of_subExecA hPA
        (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨5, by decide⟩ rfl)) hsub hloc htgt
    · intro m ih
      have hsucc_eq : addA A (succA A m) d1 = succA A (addA A m d1) := pa_succ_add hPA m d1
      have hdec5 :
        SubExecA A registerNode_0 (ZF171.VM.registers np t w a d (succA A m) (addA A (succA A m) d1) s2 pl) .norm
          (ZF171.VM.registers np t w a d m (addA A (succA A m) d1) s2 pl) := by
        dsimp only [ZF171.VM.registers]
        rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .hypothesis ⟨np, t, w, a, d, (succA A m), (addA A (succA A m) d1), s2, pl⟩ m)]
        exact subExecA_decSucc hPA rfl
      have h5 : SubExecA A registerNode_5 (ZF171.VM.registers np t w a d m (addA A (succA A m) d1) s2 pl) (.cont 1)
          (ZF171.VM.registers np t w a d m (addA A m d1) s2 pl) := by
        rw [hsucc_eq]
        exact registerNode_5_succA hPA np t w a d m (addA A m d1) s2 pl
      rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
        ⟨rPC, hrLoc, _, hrTgt⟩
      have h1 := subReachesRegsA_of_subExecA hPA hdec5
        (ProgramTree.subtree_append_node registerDAG registerNode_0 registerNode_5 4 pref hsub).1
        (ProgramTree.locate_subtree_node registerDAG registerNode_0 registerNode_5 4 pref 0 k₀.val hsub hloc).1 hrTgt
      have h2 := subReachesRegsA_of_subExecA hPA h5
        (ProgramTree.subtree_append_node registerDAG registerNode_0 registerNode_5 4 pref hsub).2 hrLoc
        (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
      exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih)
  have hgt_case : ∀ n d1 : A,
      SubExecA A registerNode_6 (ZF171.VM.registers np t w a d (addA A n (succA A d1)) n s2 pl) (.brk 1)
        (ZF171.VM.registers np t w a d d1 (zeroA A) s2 pl) := by
    intro n d1 pref k₀ hsub hloc tgt htgt
    rw [← subReachesRegsA_iff hPA]
    have hP : Definable1 A (fun n => SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t w a d (addA A n (succA A d1)) n s2 pl)
        (ZF171.VM.registers np t w a d d1 (zeroA A) s2 pl)) :=
      pa_definable1_subReachesRegsA hPA k₀ tgt
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
          (DefinableFun1.const a)
        (DefinableFun1.const d)
        (pa_definableFun1_add_f DefinableFun1.id (DefinableFun1.const (succA A d1)))
        DefinableFun1.id (DefinableFun1.const s2) (DefinableFun1.const pl)
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
          (DefinableFun1.const a)
        (DefinableFun1.const d) (DefinableFun1.const d1) (DefinableFun1.const (zeroA A))
        (DefinableFun1.const s2) (DefinableFun1.const pl)
    refine (Definable1.induction hPA hP ?_ ?_) n
    · rw [pa_zero_add hPA]
      have hdec5 : SubExecA A registerNode_0 (ZF171.VM.registers np t w a d (succA A d1) (zeroA A) s2 pl) .norm
          (ZF171.VM.registers np t w a d d1 (zeroA A) s2 pl) := by
        dsimp only [ZF171.VM.registers]
        rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .hypothesis ⟨np, t, w, a, d, (succA A d1), (zeroA A), s2, pl⟩ d1)]
        exact subExecA_decSucc hPA rfl
      exact subReachesRegsA_of_subExecA hPA
        (subExecA_nodeSeqBrk hPA (by decide) hdec5 (registerNode_5_zeroA hPA np t w a d d1 s2 pl))
        hsub hloc htgt
    · intro m ih
      have hsucc_eq : addA A (succA A m) (succA A d1) = succA A (addA A m (succA A d1)) :=
        pa_succ_add hPA m (succA A d1)
      have hdec5 : SubExecA A registerNode_0
          (ZF171.VM.registers np t w a d (addA A (succA A m) (succA A d1)) (succA A m) s2 pl) .norm
          (ZF171.VM.registers np t w a d (addA A m (succA A d1)) (succA A m) s2 pl) := by
        dsimp only [ZF171.VM.registers]
        rw [hsucc_eq,
          ← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .hypothesis ⟨np, t, w, a, d, (succA A (addA A m (succA A d1))), (succA A m), s2, pl⟩ (addA A m (succA A d1)))]
        exact subExecA_decSucc hPA rfl
      have h5 := registerNode_5_succA hPA np t w a d (addA A m (succA A d1)) m s2 pl
      rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
        ⟨rPC, hrLoc, _, hrTgt⟩
      have h1 := subReachesRegsA_of_subExecA hPA hdec5
        (ProgramTree.subtree_append_node registerDAG registerNode_0 registerNode_5 4 pref hsub).1
        (ProgramTree.locate_subtree_node registerDAG registerNode_0 registerNode_5 4 pref 0 k₀.val hsub hloc).1 hrTgt
      have h2 := subReachesRegsA_of_subExecA hPA h5
        (ProgramTree.subtree_append_node registerDAG registerNode_0 registerNode_5 4 pref hsub).2 hrLoc
        (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
      exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih)
  constructor
  · rintro rfl; exact heq_case h
  · intro hne
    rcases pa_lt_trichotomy hPA h s1 with hlt | heq | hgt
    · rcases hlt with ⟨d1, hd1⟩
      have hd1_pos : ltA A (zeroA A) (succA A d1) := (pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA d1)
      refine Or.inr ⟨succA A d1, hd1_pos, ?_⟩
      rw [← hd1]; exact hlt_case h (succA A d1) hd1_pos
    · exact absurd heq hne
    · rcases hgt with ⟨d1, hd1⟩
      refine Or.inl ⟨d1, ?_⟩
      rw [← hd1]; exact hgt_case s1 d1

private theorem registerNode_9_runsA (np t w a d s1 s2 pl : A) (h : A) :
    SubExecA A registerNode_9 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w a d (zeroA A) s1 s2 pl) := by
  intro pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun h => SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t w a d h s1 s2 pl) (ZF171.VM.registers np t w a d (zeroA A) s1 s2 pl)) :=
    pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a)
      (DefinableFun1.const d) DefinableFun1.id (DefinableFun1.const s1)
      (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a)
      (DefinableFun1.const d) (DefinableFun1.const (zeroA A)) (DefinableFun1.const s1)
      (DefinableFun1.const s2) (DefinableFun1.const pl)
  refine (Definable1.induction hPA hP ?_ ?_) h
  · exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨5, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih
    have hdec5 : SubExecA A registerNode_0 (ZF171.VM.registers np t w a d (succA A m) s1 s2 pl) .norm
        (ZF171.VM.registers np t w a d m s1 s2 pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .hypothesis ⟨np, t, w, a, d, (succA A m), s1, s2, pl⟩ m)]
      exact subExecA_decSucc hPA rfl
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec5
      (ProgramTree.subtree_append_node registerDAG registerNode_0 registerNode_8 2 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_0 registerNode_8 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 :=
      subReachesRegsA_of_subExecA hPA (subExecA_continueTo hPA 1 (ZF171.VM.registers np t w a d m s1 s2 pl))
      (ProgramTree.subtree_append_node registerDAG registerNode_0 registerNode_8 2 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih)

private theorem registerNode_10_runsA (np t w a d s2 pl : A) (h s1 : A) :
    SubExecA A registerNode_10 (ZF171.VM.registers np t w a d h s1 s2 pl) (.brk 1)
      (ZF171.VM.registers np t w a d (zeroA A) (zeroA A) s2 pl) := by
  intro pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun s1 => ∀ h : A, SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t w a d h s1 s2 pl) (ZF171.VM.registers np t w a d (zeroA A) (zeroA A) s2 pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a)
      (DefinableFun1.const d) (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA)
      (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a)
      (DefinableFun1.const d) (DefinableFun1.const (zeroA A)) (DefinableFun1.const (zeroA A))
      (DefinableFun1.const s2) (DefinableFun1.const pl)
  refine (Definable1.induction hPA hP ?_ ?_) s1 h
  · intro h_curr
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeSeqBrk hPA (by decide) (registerNode_9_runsA hPA np t w a d (zeroA A) s2 pl h_curr)
        (registerNode_5_zeroA hPA np t w a d (zeroA A) s2 pl))
      hsub hloc htgt
  · intro m ih h_curr
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 :=
      subReachesRegsA_of_subExecA hPA (registerNode_9_runsA hPA np t w a d (succA A m) s2 pl h_curr)
      (ProgramTree.subtree_append_node registerDAG registerNode_9 registerNode_5 5 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_9 registerNode_5 5 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA (registerNode_5_succA hPA np t w a d (zeroA A) m s2 pl)
      (ProgramTree.subtree_append_node registerDAG registerNode_9 registerNode_5 5 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 (ih (zeroA A)))

theorem registerNode_11_runsA (np t w a d h s1 s2 pl : A) :
    (h = s1 → SubExecA A registerNode_11 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w a d (zeroA A) (zeroA A) s2 pl)) ∧
    (h ≠ s1 → SubExecA A registerNode_11 (ZF171.VM.registers np t w a d h s1 s2 pl) (.brk 1)
      (ZF171.VM.registers np t w a d (zeroA A) (zeroA A) s2 pl)) := by
  constructor
  · intro heq
    have h6 := (registerNode_6_runsA hPA np t w a d s2 pl h s1).1 heq
    have h7 : SubExecA A registerNode_7 (ZF171.VM.registers np t w a d h s1 s2 pl) (.brk 1)
        (ZF171.VM.registers np t w a d (zeroA A) (zeroA A) s2 pl) :=
      subExecA_nodeSeqBrk hPA (by decide) h6 (subExecA_decZero hPA ⟨6, by decide⟩ rfl)
    exact subExecA_nodeLeftBrk1 h7
  · intro hne
    rcases (registerNode_6_runsA hPA np t w a d s2 pl h s1).2 hne with ⟨h', h6⟩ | ⟨s1', hs1', h6⟩
    · have h7 : SubExecA A registerNode_7 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
          (ZF171.VM.registers np t w a d h' (zeroA A) s2 pl) :=
        subExecA_nodeLeftBrk1 h6
      exact subExecA_nodeSeqBrk hPA (by decide) h7 (registerNode_10_runsA hPA np t w a d s2 pl h'
        (zeroA A))
    · rcases pa_cases hPA s1' with hzs | ⟨v', rfl⟩
      · exact absurd hzs (fun hz => pa_lt_irrefl hPA _ (hz ▸ hs1'))
      · have hdec6 : SubExecA A registerNode_1 (ZF171.VM.registers np t w a d (zeroA A) (succA A v') s2 pl) .norm
            (ZF171.VM.registers np t w a d (zeroA A) v' s2 pl) := by
          dsimp only [ZF171.VM.registers]
          rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨np, t, w, a, d, (zeroA A), (succA A v'), s2, pl⟩ v')]
          exact subExecA_decSucc hPA rfl
        have h7 : SubExecA A registerNode_7 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
            (ZF171.VM.registers np t w a d (zeroA A) v' s2 pl) :=
          subExecA_nodeSeqNorm hPA h6 hdec6
        exact subExecA_nodeSeqBrk hPA (by decide) h7 (registerNode_10_runsA hPA np t w a d s2 pl
          (zeroA A) v')

-- Helper: move/copy loops `registerNode_19`, `registerNode_26`, `registerNode_29`
private theorem registerNode_19_runsA (np t w a d h pl : A) (_k s1 s2 : A) :
    SubExecA A registerNode_19 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w a d h (addA A s1 s2) (zeroA A) pl) := by
  convert OpenTuring.RegisterMachine.ModelTree.Loops.transfer
      (root := registerDAG) (fallback := fun _ => .halt) hPA
      registerDAG_wellFormed registerDAG_depths ⟨7, by decide⟩ ⟨6, by decide⟩ (by decide)
      (ZF171.VM.registers np t w a d h s1 s2 pl) using 1 <;>
    first | rfl | (funext reg; match reg with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
      | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl)

private theorem registerNode_25_runsA (np t a d h s1 pl : A) (w s2 : A) :
    SubExecA A registerNode_25 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t (addA A w s2) a d h s1 (zeroA A) pl) := by
  convert OpenTuring.RegisterMachine.ModelTree.Loops.transfer
      (root := registerDAG) (fallback := fun _ => .halt) hPA
      registerDAG_wellFormed registerDAG_depths ⟨7, by decide⟩ ⟨2, by decide⟩ (by decide)
      (ZF171.VM.registers np t w a d h s1 s2 pl) using 1 <;>
    first | rfl | (funext reg; match reg with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
      | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl)

private theorem registerNode_28_runsA (np t w a d pl : A) (h s1 s2 : A) :
    SubExecA A registerNode_28 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w a d (addA A h s1) (zeroA A) s2 pl) := by
  convert OpenTuring.RegisterMachine.ModelTree.Loops.transfer
      (root := registerDAG) (fallback := fun _ => .halt) hPA
      registerDAG_wellFormed registerDAG_depths ⟨6, by decide⟩ ⟨5, by decide⟩ (by decide)
      (ZF171.VM.registers np t w a d h s1 s2 pl) using 1 <;>
    first | rfl | (funext reg; match reg with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
      | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl)

-- Cantor unpairing `registerNode_23` (on `w`)
private theorem registerNode_16_zeroA (np t w a d h s2 pl : A) :
    SubExecA A registerNode_16 (ZF171.VM.registers np t w a d h (zeroA A) s2 pl) .norm
      (ZF171.VM.registers np t w a d h (zeroA A) s2 pl) :=
  subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨6, by decide⟩ rfl)

private theorem registerNode_16_succA (np t w a d h c s2 pl : A) :
    SubExecA A registerNode_16 (ZF171.VM.registers np t w a d h (succA A c) s2 pl) (.cont 1)
      (ZF171.VM.registers np t w a d h c (succA A s2) pl) := by
  have hdec6 : SubExecA A registerNode_1 (ZF171.VM.registers np t w a d h (succA A c) s2 pl) .norm
      (ZF171.VM.registers np t w a d h c s2 pl) := by
    dsimp only [ZF171.VM.registers]
    rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨np, t, w, a, d, h, (succA A c), s2, pl⟩ c)]
    exact subExecA_decSucc hPA rfl
  have hinc7 : SubExecA A registerNode_15 (ZF171.VM.registers np t w a d h c s2 pl) (.cont 2)
      (ZF171.VM.registers np t w a d h c (succA A s2) pl) := by
    dsimp only [ZF171.VM.registers]
    rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₂ ⟨np, t, w, a, d, h, c, s2, pl⟩ (succA A s2))]
    exact subExecA_incContinue hPA ⟨7, by decide⟩ 2 _
  exact subExecA_nodeSeqContEsc hPA hdec6 hinc7

private theorem registerNode_22_step_zeroA (np t w a d h s2 pl : A) :
    SubExecA A registerNode_22 (ZF171.VM.registers np t w a d h (zeroA A) s2 pl) (.cont 1)
      (ZF171.VM.registers np t w a d h (succA A s2) (zeroA A) pl) := by
  have h16 := registerNode_16_zeroA hPA np t w a d h s2 pl
  have h19 := registerNode_19_runsA hPA np t w a d h pl (zeroA A) (zeroA A) s2
  rw [pa_zero_add hPA] at h19
  have h20 : SubExecA A registerNode_20 (ZF171.VM.registers np t w a d h (zeroA A) s2 pl) .norm
      (ZF171.VM.registers np t w a d h s2 (zeroA A) pl) :=
    subExecA_nodeSeqNorm hPA h16 h19
  have hinc6 : SubExecA A registerNode_21 (ZF171.VM.registers np t w a d h s2 (zeroA A) pl) (.cont 2)
      (ZF171.VM.registers np t w a d h (succA A s2) (zeroA A) pl) := by
    dsimp only [ZF171.VM.registers]
    rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨np, t, w, a, d, h, s2, (zeroA A), pl⟩ (succA A s2))]
    exact subExecA_incContinue hPA ⟨6, by decide⟩ 2 _
  exact subExecA_nodeSeqContEsc hPA h20 hinc6

private theorem registerNode_22_step_succA (np t w a d h c s2 pl : A) :
    SubExecA A registerNode_22 (ZF171.VM.registers np t w a d h (succA A c) s2 pl) (.cont 1)
      (ZF171.VM.registers np t w a d h c (succA A s2) pl) :=
  subExecA_nodeLeftCont (by decide)
    (subExecA_nodeLeftCont (by decide) (registerNode_16_succA hPA np t w a d h c s2 pl))

private theorem registerNode_23_diagA (np t a d_r h pl : A) (w : A) :
    SubExecA A registerNode_23 (ZF171.VM.registers np t w a d_r h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np t (zeroA A) a d_r h (fstC A w) (sndC A w) pl) := by
  refine OpenTuring.RegisterMachine.ModelTree.Loops.unpair
    (root := registerDAG) (fallback := fun _ => .halt) (size := 6)
    (l := registerNode_14) (r := registerNode_22) hPA registerDAG_wellFormed
    (fun n x y => ZF171.VM.registers np t n a d_r h x y pl) ?_ ?_ ?_ ?_ ?_ w
  · intro f g u hf hg hu reg
    match reg with
    | ⟨2, _⟩ => exact hf
    | ⟨6, _⟩ => exact hg
    | ⟨7, _⟩ => exact hu
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨8, _⟩ => exact .const _
  · intro x y
    exact subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨2, by decide⟩ rfl)
  · intro n x y
    dsimp only [ZF171.VM.registers]
    rw [← Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers
      .stack ⟨np, t, succA A n, a, d_r, h, x, y, pl⟩ n]
    exact subExecA_decSucc hPA rfl
  · intro n y
    exact registerNode_22_step_zeroA hPA np t n a d_r h y pl
  · intro n x y
    exact registerNode_22_step_succA hPA np t n a d_r h x y pl

private theorem registerNode_26_runsA (np t w a d h pl : A) :
    SubExecA A registerNode_26 (ZF171.VM.registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np t (sndC A w) a d h (fstC A w) (zeroA A) pl) := by
  have h24 := registerNode_23_diagA hPA np t a d h pl w
  have h26 := registerNode_25_runsA hPA np t a d h (fstC A w) pl (zeroA A) (sndC A w)
  rw [pa_zero_add hPA] at h26
  exact subExecA_nodeSeqNorm hPA h24 h26

private theorem registerNode_29_runsA (np t w a d pl : A) :
    SubExecA A registerNode_29 (ZF171.VM.registers np t w a d (zeroA A) (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np t (sndC A w) a d (fstC A w) (zeroA A) (zeroA A) pl) := by
  have h27 := registerNode_26_runsA hPA np t w a d (zeroA A) pl
  have h29 := registerNode_28_runsA hPA np t (sndC A w) a d pl (zeroA A) (fstC A w) (zeroA A)
  rw [pa_zero_add hPA] at h29
  exact subExecA_nodeSeqNorm hPA h27 h29

theorem registerNode_30_runsA (np t w a d h s1 pl : A) :
    (h = s1 → SubExecA A registerNode_30 (ZF171.VM.registers np t w a d h s1 (zeroA A) pl) .halt
      (ZF171.VM.registers np t w a d (zeroA A) (zeroA A) (zeroA A) pl)) ∧
    (h ≠ s1 → SubExecA A registerNode_30 (ZF171.VM.registers np t w a d h s1 (zeroA A) pl) .norm
      (ZF171.VM.registers np t (sndC A w) a d (fstC A w) (zeroA A) (zeroA A) pl)) := by
  constructor
  · intro heq
    exact subExecA_nodeLeftHalt (subExecA_nodeSeqHalt hPA
      ((registerNode_11_runsA hPA np t w a d h s1 (zeroA A) pl).1 heq) (subExecA_halt hPA _))
  · intro hne
    exact subExecA_nodeSeqNorm hPA
      (subExecA_nodeLeftBrk1 ((registerNode_11_runsA hPA np t w a d h s1 (zeroA A) pl).2 hne))
      (registerNode_29_runsA hPA np t w a d pl)

omit hPA in
private theorem pa_definableFun1_mul_f {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => mulA A (f x) (g x)) :=
  DefinableFun1.app2 DefinableFun2.mul hf hg

-- `registerNode_36 .. registerNode_50`: pop/fetch next proof-word code from `(np, pl)` to `(a, pl')`
private theorem registerNode_36_runsA (t w a d h pl : A) :
    ∀ np s1 s2 : A, SubExecA A registerNode_36 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers (zeroA A) t w a d h (addA A s1 np) (addA A s2 np) pl) := by
  intro np s1 s2
  convert OpenTuring.RegisterMachine.ModelTree.Loops.copyTwo
      (root := registerDAG) (fallback := fun _ => .halt) hPA
      registerDAG_wellFormed registerDAG_depths ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨6, by decide⟩
      (by decide) (by decide) (by decide) (ZF171.VM.registers np t w a d h s1 s2 pl) using 1
  · rfl
  · funext reg
    match reg with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
    | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

private theorem registerNode_39_runsA (t w a d h s2 pl : A) :
    ∀ np s1 : A, SubExecA A registerNode_39 (ZF171.VM.registers np t w a d h s1 s2 pl) (.contBrk 1)
      (ZF171.VM.registers (succA A (addA A np s1)) t w a d h (zeroA A) s2 pl) := by
  intro np s1 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun s1 => ∀ np : A, SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t w a d h s1 s2 pl)
      (ZF171.VM.registers (succA A (addA A np s1)) t w a d h (zeroA A) s2 pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (pa_definableFun1_cSnd hPA) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_cFst hPA) (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.succ.comp (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA)
        (pa_definableFun1_cFst hPA)))
      (DefinableFun1.const t) (DefinableFun1.const w) (DefinableFun1.const a)
      (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const s2) (DefinableFun1.const pl)
  refine (Definable1.induction hPA hP ?_ ?_) s1 np
  · intro np'
    rw [(basicLaws_of_model hPA).add_zero]
    have hinc0 : SubExecA A registerNode_37 (ZF171.VM.registers np' t w a d h (zeroA A) s2 pl) .norm
        (ZF171.VM.registers (succA A np') t w a d h (zeroA A) s2 pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .candidate ⟨np', t, w, a, d, h, (zeroA A), s2, pl⟩ (succA A np'))]
      exact subExecA_inc hPA ⟨0, by decide⟩ _
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeSeqContBrkEsc hPA hinc0 (subExecA_decCont1_zero hPA ⟨6, by decide⟩ rfl))
      hsub hloc htgt
  · intro m ih np'
    have hinc0 : SubExecA A registerNode_37 (ZF171.VM.registers np' t w a d h (succA A m) s2 pl) .norm
        (ZF171.VM.registers (succA A np') t w a d h (succA A m) s2 pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .candidate ⟨np', t, w, a, d, h, (succA A m), s2, pl⟩ (succA A np'))]
      exact subExecA_inc hPA ⟨0, by decide⟩ _
    have hdec6 : SubExecA A registerNode_38 (ZF171.VM.registers (succA A np') t w a d h (succA A m) s2 pl) (.cont 1)
        (ZF171.VM.registers (succA A np') t w a d h m s2 pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨(succA A np'), t, w, a, d, h, (succA A m), s2, pl⟩ m)]
      exact subExecA_decCont1_succ hPA rfl
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hinc0
      (ProgramTree.subtree_append_node registerDAG registerNode_37 registerNode_38 2 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_37 registerNode_38 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hdec6
      (ProgramTree.subtree_append_node registerDAG registerNode_37 registerNode_38 2 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    have ih' := ih (succA A np')
    rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

open Classical in
private theorem registerNode_41_runsA (np t w a d h pl : A) :
    SubExecA A registerNode_41 (ZF171.VM.registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers (if pl = zeroA A then succA A np else np) t w a d h (zeroA A) (if pl = zeroA A then np else zeroA A)
        (if pl = zeroA A then zeroA A else subA A pl (ofNatA A 1))) := by
  rcases pa_cases hPA pl with rfl | ⟨p, rfl⟩
  · simp only [↓reduceIte]
    have h32 : SubExecA A registerNode_32 (ZF171.VM.registers np t w a d h (zeroA A) (zeroA A) (zeroA A)) .norm
        (ZF171.VM.registers np t w a d h (zeroA A) (zeroA A) (zeroA A)) :=
      subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨8, by decide⟩ rfl)
    have h36 := registerNode_36_runsA hPA t w a d h (zeroA A) np (zeroA A) (zeroA A)
    simp only [pa_zero_add hPA] at h36
    have h39 := registerNode_39_runsA hPA t w a d h np (zeroA A) (zeroA A) np
    simp only [pa_zero_add hPA] at h39
    exact subExecA_nodeSeqNorm hPA h32 (subExecA_nodeSeqContBrk1 hPA h36 h39)
  · have hsub_one : subA A (succA A p) (ofNatA A 1) = p := by
      apply pa_sub_eq_of_add_eq hPA
      rw [show ofNatA A 1 = succA A (zeroA A) from rfl, pa_add_comm hPA (succA A (zeroA A)) p,
        (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]
    simp only [(basicLaws_of_model hPA).succ_ne_zero p, ↓reduceIte, hsub_one]
    have hdec : SubExecA A registerNode_31 (ZF171.VM.registers np t w a d h (zeroA A) (zeroA A) (succA A p)) .norm
        (ZF171.VM.registers np t w a d h (zeroA A) (zeroA A) p) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .pending ⟨np, t, w, a, d, h, (zeroA A), (zeroA A), (succA A p)⟩ p)]
      exact subExecA_decSucc hPA rfl
    exact subExecA_nodeLeftBrk1 (subExecA_nodeSeqBrk hPA (by decide) hdec
      (subExecA_breakTo hPA 1 _))

private theorem registerNode_42_zeroA (np t w a d h s1 s2 : A) :
    SubExecA A registerNode_42 (ZF171.VM.registers np t w a d h s1 s2 (zeroA A)) .norm
      (ZF171.VM.registers np t w a d h s1 s2 (zeroA A)) :=
  subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨8, by decide⟩ rfl)

private theorem registerNode_42_diagA (np t w a d h pl : A) :
    SubExecA A registerNode_42 (ZF171.VM.registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np t w a d h (fstC A pl) (sndC A pl) (zeroA A)) := by
  refine OpenTuring.RegisterMachine.ModelTree.Loops.unpair
    (root := registerDAG) (fallback := fun _ => .halt) (size := 6)
    (l := registerNode_31) (r := registerNode_22) hPA registerDAG_wellFormed
    (fun n x y => ZF171.VM.registers np t w a d h x y n) ?_ ?_ ?_ ?_ ?_ pl
  · intro f g u hf hg hu reg
    match reg with
    | ⟨8, _⟩ => exact hf
    | ⟨6, _⟩ => exact hg
    | ⟨7, _⟩ => exact hu
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => exact .const _
  · intro x y
    exact registerNode_42_zeroA hPA np t w a d h x y
  · intro n x y
    dsimp only [ZF171.VM.registers]
    rw [← Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers
      .pending ⟨np, t, w, a, d, h, x, y, succA A n⟩ n]
    exact subExecA_decSucc hPA rfl
  · intro n y
    exact registerNode_22_step_zeroA hPA np t w a d h y n
  · intro n x y
    exact registerNode_22_step_succA hPA np t w a d h x y n

private theorem registerNode_44_runsA (np t w a d h s1 : A) :
    ∀ pl s2 : A, SubExecA A registerNode_44 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w a d h s1 (zeroA A) (addA A pl s2)) := by
  intro pl s2
  convert OpenTuring.RegisterMachine.ModelTree.Loops.transfer
      (root := registerDAG) (fallback := fun _ => .halt) hPA
      registerDAG_wellFormed registerDAG_depths ⟨7, by decide⟩ ⟨8, by decide⟩ (by decide)
      (ZF171.VM.registers np t w a d h s1 s2 pl) using 1
  · rfl
  · funext reg
    match reg with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
    | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

private theorem registerNode_45_runsA (np t w a d h pl : A) :
    SubExecA A registerNode_45 (ZF171.VM.registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np t w a d h (fstC A pl) (zeroA A) (sndC A pl)) := by
  have h43 := registerNode_42_diagA hPA np t w a d h pl
  have h45 := registerNode_44_runsA hPA np t w a d h (fstC A pl) (zeroA A) (sndC A pl)
  rw [pa_zero_add hPA] at h45
  exact subExecA_nodeSeqNorm hPA h43 h45

private theorem registerNode_47_runsA (np t w d h s2 pl : A) :
    ∀ a s1 : A, SubExecA A registerNode_47 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w (addA A a s1) d h (zeroA A) s2 pl) := by
  intro a s1
  convert OpenTuring.RegisterMachine.ModelTree.Loops.transfer
      (root := registerDAG) (fallback := fun _ => .halt) hPA
      registerDAG_wellFormed registerDAG_depths ⟨6, by decide⟩ ⟨3, by decide⟩ (by decide)
      (ZF171.VM.registers np t w a d h s1 s2 pl) using 1
  · rfl
  · funext reg
    match reg with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
    | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

open Classical in
theorem registerNode_49_runsA (np t w d h pl : A) :
    let code := if pl = zeroA A then pairC A (zeroA A) np else subA A pl (ofNatA A 1)
    let np' := if pl = zeroA A then succA A np else np
    SubExecA A registerNode_49 (ZF171.VM.registers np t w (zeroA A) d h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np' t w (fstC A code) d h (zeroA A) (zeroA A) (sndC A code)) := by
  intro code np'
  have h42 := registerNode_41_runsA hPA np t w (zeroA A) d h pl
  rcases pa_cases hPA pl with rfl | ⟨p, rfl⟩
  · simp only [↓reduceIte] at h42
    have h43 := registerNode_42_zeroA hPA (succA A np) t w (zeroA A) d h (zeroA A) np
    have h45 := registerNode_44_runsA hPA (succA A np) t w (zeroA A) d h (zeroA A) (zeroA A) np
    have h48 := registerNode_47_runsA hPA (succA A np) t w d h (zeroA A) np (zeroA A) (zeroA A)
    simp only [pa_zero_add hPA] at h45 h48
    simp only [code, np', ↓reduceIte, pa_fstC_pairC hPA, pa_sndC_pairC hPA]
    exact subExecA_nodeSeqNorm hPA h42
      (subExecA_nodeSeqNorm hPA (subExecA_nodeSeqNorm hPA h43 h45) h48)
  · simp only [(basicLaws_of_model hPA).succ_ne_zero p, ↓reduceIte] at h42
    let k := subA A (succA A p) (ofNatA A 1)
    have h46 := registerNode_45_runsA hPA np t w (zeroA A) d h k
    have h48 := registerNode_47_runsA hPA np t w d h (zeroA A) (sndC A k) (zeroA A) (fstC A k)
    rw [pa_zero_add hPA] at h48
    simp only [code, np', (basicLaws_of_model hPA).succ_ne_zero p, ↓reduceIte]
    exact subExecA_nodeSeqNorm hPA h42 (subExecA_nodeSeqNorm hPA h46 h48)

-- `registerNode_51 .. registerNode_59`: `PAIR_CORE_5` (`decCont1`-based Cantor pairing) & `p0`
private theorem registerNode_51_runsA (np t a d h s2 pl : A) :
    ∀ w s1 : A, SubExecA A registerNode_51 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t (zeroA A) a d h (addA A s1 w) s2 pl) := by
  intro w s1
  convert OpenTuring.RegisterMachine.ModelTree.Loops.transfer
      (root := registerDAG) (fallback := fun _ => .halt) hPA
      registerDAG_wellFormed registerDAG_depths ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide)
      (ZF171.VM.registers np t w a d h s1 s2 pl) using 1 <;>
    first | rfl | (funext reg; match reg with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
      | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl)

theorem registerNode_54_runsA (np w a d h s2 pl : A) :
    ∀ t s1 : A, SubExecA A registerNode_54 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np (zeroA A) w a d h (addA A s1 t) s2 pl) := by
  intro t s1
  convert OpenTuring.RegisterMachine.ModelTree.Loops.transfer
      (root := registerDAG) (fallback := fun _ => .halt) hPA
      registerDAG_wellFormed registerDAG_depths ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide)
      (ZF171.VM.registers np t w a d h s1 s2 pl) using 1 <;>
    first | rfl | (funext reg; match reg with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
      | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl)

private theorem registerNode_56_step_succA (np t w ar d h c s2 pl : A) :
    SubExecA A registerNode_56 (ZF171.VM.registers np t w ar d h (succA A c) s2 pl) (.cont 1)
      (ZF171.VM.registers np t w ar d h c (succA A s2) pl) :=
  subExecA_nodeLeftCont (by decide)
    (subExecA_nodeLeftCont (by decide) (registerNode_16_succA hPA np t w ar d h c s2 pl))

private theorem registerNode_56_zero_zeroA (np w ar d h k pl : A) :
    SubExecA A registerNode_56 (ZF171.VM.registers np (zeroA A) w ar d h (zeroA A) k pl) (.contBrk 1)
      (ZF171.VM.registers np (zeroA A) w ar d h (zeroA A) k pl) := by
  have h54 := registerNode_54_runsA hPA np w ar d h k pl (zeroA A) (zeroA A)
  rw [(basicLaws_of_model hPA).add_zero] at h54
  have h55 : SubExecA A registerNode_55 (ZF171.VM.registers np (zeroA A) w ar d h (zeroA A) k pl) .norm
      (ZF171.VM.registers np (zeroA A) w ar d h (zeroA A) k pl) :=
    subExecA_nodeSeqNorm hPA (registerNode_16_zeroA hPA np (zeroA A) w ar d h k pl) h54
  exact subExecA_nodeSeqContBrkEsc hPA h55 (subExecA_decCont1_zero hPA ⟨6, by decide⟩ rfl)

/-- With a zero second coordinate the right subtree transfers the incremented
top back to scratch, consumes the extra unit, and resumes at the axis. -/
private theorem registerNode_56_reset (np w ar d h pl x k : A)
    {ex : ProgramTree.Exit} {out : Fin registerCount → A}
    (rest : SubExecA A registerNode_56
      (ZF171.VM.registers np (zeroA A) w ar d h x k pl) ex out) :
    SubExecA A registerNode_56
      (ZF171.VM.registers np (succA A x) w ar d h (zeroA A) k pl) ex out := by
  have moved := registerNode_54_runsA hPA np w ar d h k pl (succA A x) (zeroA A)
  rw [pa_zero_add hPA] at moved
  have left := subExecA_nodeSeqNorm (n := 4) hPA
    (registerNode_16_zeroA hPA np (succA A x) w ar d h k pl) moved
  have right : SubExecA A registerNode_38
      (ZF171.VM.registers np (zeroA A) w ar d h (succA A x) k pl) (.cont 1)
      (ZF171.VM.registers np (zeroA A) w ar d h x k pl) := by
    dsimp only [ZF171.VM.registers]
    rw [← Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers
      .scratch₁ ⟨np, zeroA A, w, ar, d, h, succA A x, k, pl⟩ x]
    exact subExecA_decCont1_succ hPA rfl
  exact subExecA_nodeSeqContLoop hPA left right rest

/-- `PAIR_CORE_5` (`registerNode_57`) inside `A ⊨ PA`: `(t, s1, k) → (0, 0, k + pairC A t s1)`. -/
private theorem registerNode_57_runsA (np w ar d h pl : A) :
    ∀ t s1 k : A, SubExecA A registerNode_57 (ZF171.VM.registers np t w ar d h s1 k pl) .norm
      (ZF171.VM.registers np (zeroA A) w ar d h (zeroA A) (addA A k (pairC A t s1)) pl) := by
  have inc (x y k : A) : SubExecA A registerNode_52
      (ZF171.VM.registers np x w ar d h y k pl) .norm
      (ZF171.VM.registers np (succA A x) w ar d h y k pl) := by
    dsimp only [ZF171.VM.registers]
    rw [← Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers
      .top ⟨np, x, w, ar, d, h, y, k, pl⟩ (succA A x)]
    exact subExecA_inc hPA ⟨1, by decide⟩ _
  refine OpenTuring.RegisterMachine.ModelTree.Loops.pair
    (root := registerDAG) (fallback := fun _ => .halt) (size := 6)
    (l := registerNode_52) (r := registerNode_56) hPA registerDAG_wellFormed
    (fun x y k => ZF171.VM.registers np x w ar d h y k pl) ?_ ?_ inc ?_ ?_
  · intro f g u hf hg hu reg
    match reg with
    | ⟨1, _⟩ => exact hf
    | ⟨6, _⟩ => exact hg
    | ⟨7, _⟩ => exact hu
    | ⟨0, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨8, _⟩ => exact .const _
  · intro k
    exact subExecA_nodeSeqContBrk1 hPA (inc _ _ k)
      (registerNode_56_reset hPA np w ar d h pl (zeroA A) k
        (registerNode_56_zero_zeroA hPA np w ar d h k pl))
  · intro y k
    exact registerNode_56_reset hPA np w ar d h pl (succA A y) k
      (registerNode_56_step_succA hPA np (zeroA A) w ar d h y k pl)
  · intro x y k
    exact registerNode_56_step_succA hPA np (succA A x) w ar d h y k pl

theorem registerNode_59_runsA (np t w a d h pl : A) :
    SubExecA A registerNode_59 (ZF171.VM.registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np (zeroA A) (pairC A t w) a d h (zeroA A) (zeroA A) pl) := by
  have h51 := registerNode_51_runsA hPA np t a d h (zeroA A) pl w (zeroA A)
  have h57 := registerNode_57_runsA hPA np (zeroA A) a d h pl t w (zeroA A)
  have h25 := registerNode_25_runsA hPA np (zeroA A) a d h (zeroA A) pl (zeroA A) (pairC A t w)
  simp only [pa_zero_add hPA] at h51 h57 h25
  exact subExecA_nodeSeqNorm hPA h51 (subExecA_nodeSeqNorm hPA h57 h25)

private theorem registerNode_61_runsA (np w a d pl : A) :
    ∀ t h s1 : A, SubExecA A registerNode_61 (ZF171.VM.registers np t w a d h s1 (zeroA A) pl) .norm
      (ZF171.VM.registers np (addA A t h) w a d (zeroA A) (addA A s1 h) (zeroA A) pl) := by
  intro t h s1
  convert OpenTuring.RegisterMachine.ModelTree.Loops.copyTwo
      (root := registerDAG) (fallback := fun _ => .halt) hPA
      registerDAG_wellFormed registerDAG_depths ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨6, by decide⟩
      (by decide) (by decide) (by decide) (ZF171.VM.registers np t w a d h s1 (zeroA A) pl) using 1 <;>
    first | rfl | (funext reg; match reg with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
      | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl)

theorem registerNode_62_runsA (np t w a d h s1 pl : A) :
    SubExecA A registerNode_62 (ZF171.VM.registers np t w a d h s1 (zeroA A) pl) .norm
      (ZF171.VM.registers np (addA A t h) w a d (addA A s1 h) (zeroA A) (zeroA A) pl) := by
  have h68 := registerNode_61_runsA hPA np w a d pl t h s1
  have h29 := registerNode_28_runsA hPA np (addA A t h) w a d pl (zeroA A) (addA A s1 h) (zeroA A)
  rw [pa_zero_add hPA] at h29
  exact subExecA_nodeSeqNorm hPA h68 h29

theorem registerNode_63_runsA (np t w a d h pl : A) :
    SubExecA A registerNode_63 (ZF171.VM.registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np h (pairC A t w) a d h (zeroA A) (zeroA A) pl) := by
  have h65 := registerNode_59_runsA hPA np t w a d h pl
  have h69 := registerNode_62_runsA hPA np (zeroA A) (pairC A t w) a d h (zeroA A) pl
  simp only [pa_zero_add hPA] at h69
  exact subExecA_nodeSeqNorm hPA h65 h69

-- `registerNode_65 .. registerNode_172`: `d`/`a`/`opI`/`unpH`/`a7Head`/`aToT`/`gate` blocks
private theorem registerNode_65_runsA (np w a h pl : A) :
    ∀ t d s1 : A, SubExecA A registerNode_65 (ZF171.VM.registers np t w a d h s1 (zeroA A) pl) .norm
      (ZF171.VM.registers np (addA A t d) w a (zeroA A) h (addA A s1 d) (zeroA A) pl) := by
  intro t d s1
  convert OpenTuring.RegisterMachine.ModelTree.Loops.copyTwo
      (root := registerDAG) (fallback := fun _ => .halt) hPA
      registerDAG_wellFormed registerDAG_depths ⟨4, by decide⟩ ⟨1, by decide⟩ ⟨6, by decide⟩
      (by decide) (by decide) (by decide) (ZF171.VM.registers np t w a d h s1 (zeroA A) pl) using 1 <;>
    first | rfl | (funext reg; match reg with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
      | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl)

private theorem registerNode_67_runsA (np t w a h s2 pl : A) :
    ∀ d s1 : A, SubExecA A registerNode_67 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w a (addA A d s1) h (zeroA A) s2 pl) := by
  intro d s1
  convert OpenTuring.RegisterMachine.ModelTree.Loops.transfer
      (root := registerDAG) (fallback := fun _ => .halt) hPA
      registerDAG_wellFormed registerDAG_depths ⟨6, by decide⟩ ⟨4, by decide⟩ (by decide)
      (ZF171.VM.registers np t w a d h s1 s2 pl) using 1 <;>
    first | rfl | (funext reg; match reg with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
      | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl)

theorem registerNode_69_runsA (np t w a d h pl : A) :
    SubExecA A registerNode_69 (ZF171.VM.registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np d (pairC A t w) a d h (zeroA A) (zeroA A) pl) := by
  have h65 := registerNode_59_runsA hPA np t w a d h pl
  have h72 := registerNode_65_runsA hPA np (pairC A t w) a h pl (zeroA A) d (zeroA A)
  have h74 := registerNode_67_runsA hPA np (addA A (zeroA A) d) (pairC A t w) a h (zeroA A) pl
    (zeroA A) (addA A (zeroA A) d)
  simp only [pa_zero_add hPA] at h72 h74
  have h75 :
    SubExecA A registerNode_68 (ZF171.VM.registers np (zeroA A) (pairC A t w) a d h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np d (pairC A t w) a d h (zeroA A) (zeroA A) pl) :=
    subExecA_nodeSeqNorm hPA h72 h74
  exact subExecA_nodeSeqNorm hPA h65 h75

private theorem registerNode_71_runsA (np w a d h s2 pl : A) (t : A) :
    SubExecA A registerNode_71 (ZF171.VM.registers np t w a d h (zeroA A) s2 pl) .norm
      (ZF171.VM.registers np (addA A t (ofNatA A 4)) w a d h (zeroA A) s2 pl) := by
  have hi1 : SubExecA A registerNode_52 (ZF171.VM.registers np t w a d h (zeroA A) s2 pl) .norm
      (ZF171.VM.registers np (succA A t) w a d h (zeroA A) s2 pl) := by
    dsimp only [ZF171.VM.registers]
    rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨np, t, w, a, d, h, (zeroA A), s2, pl⟩ (succA A t))]
    exact subExecA_inc hPA ⟨1, by decide⟩ _
  have hi2 : SubExecA A registerNode_52 (ZF171.VM.registers np (succA A t) w a d h (zeroA A) s2 pl) .norm
      (ZF171.VM.registers np (succA A (succA A t)) w a d h (zeroA A) s2 pl) := by
    dsimp only [ZF171.VM.registers]
    rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨np, (succA A t), w, a, d, h, (zeroA A), s2, pl⟩ (succA A (succA A t)))]
    exact subExecA_inc hPA ⟨1, by decide⟩ _
  have hi3 : SubExecA A registerNode_52 (ZF171.VM.registers np (succA A (succA A t)) w a d h (zeroA A) s2 pl) .norm
      (ZF171.VM.registers np (succA A (succA A (succA A t))) w a d h (zeroA A) s2 pl) := by
    dsimp only [ZF171.VM.registers]
    rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨np, (succA A (succA A t)), w, a, d, h, (zeroA A), s2, pl⟩ (succA A (succA A (succA A t))))]
    exact subExecA_inc hPA ⟨1, by decide⟩ _
  have hi4 :
    SubExecA A registerNode_52 (ZF171.VM.registers np (succA A (succA A (succA A t))) w a d h (zeroA A) s2 pl) .norm
      (ZF171.VM.registers np (addA A t (ofNatA A 4)) w a d h (zeroA A) s2 pl) := by
    have hs4 : succA A (succA A (succA A (succA A t))) = addA A t (ofNatA A 4) := by
      rw [show ofNatA A 4 = succA A (ofNatA A 3) from rfl, (basicLaws_of_model hPA).add_succ,
        show ofNatA A 3 = succA A (ofNatA A 2) from rfl, (basicLaws_of_model hPA).add_succ,
        show ofNatA A 2 = succA A (ofNatA A 1) from rfl, (basicLaws_of_model hPA).add_succ,
        show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]
    dsimp only [ZF171.VM.registers]
    rw [← hs4, ← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨np, (succA A (succA A (succA A t))), w, a, d, h, (zeroA A), s2, pl⟩ (succA A (succA A (succA A (succA A t)))))]
    exact subExecA_inc hPA ⟨1, by decide⟩ _
  exact subExecA_nodeSeqNorm hPA (subExecA_nodeSeqNorm hPA hi1 hi2)
    (subExecA_nodeSeqNorm hPA hi3 hi4)

private theorem registerNode_73_runsA (np w a d h pl : A) :
    ∀ m t : A, SubExecA A registerNode_73 (ZF171.VM.registers np t w a d h (zeroA A) m pl) (.contBrk 1)
      (ZF171.VM.registers np (addA A t (mulA A (ofNatA A 4) (succA A m))) w a d h (zeroA A) (zeroA A) pl) :=
        by
  intro m t pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun m => ∀ t : A, SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t w a d h (zeroA A) m pl)
      (ZF171.VM.registers np (addA A t (mulA A (ofNatA A 4) (succA A m))) w a d h (zeroA A) (zeroA A) pl)) :=
        by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (pa_definableFun1_cSnd hPA) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const (zeroA A)) (pa_definableFun1_cFst hPA) (DefinableFun1.const pl)
      (DefinableFun1.const np)
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA)
        (pa_definableFun1_mul_f (DefinableFun1.const (ofNatA A 4))
          (DefinableFun1.succ.comp (pa_definableFun1_cFst hPA))))
      (DefinableFun1.const w) (DefinableFun1.const a) (DefinableFun1.const d)
      (DefinableFun1.const h) (DefinableFun1.const (zeroA A)) (DefinableFun1.const (zeroA A))
      (DefinableFun1.const pl)
  refine (Definable1.induction hPA hP ?_ ?_) m t
  · intro t'
    have hm1 : mulA A (ofNatA A 4) (succA A (zeroA A)) = ofNatA A 4 := by
      rw [(basicLaws_of_model hPA).mul_succ, (basicLaws_of_model hPA).mul_zero, pa_zero_add hPA]
    rw [hm1]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeSeqContBrkEsc hPA (registerNode_71_runsA hPA np w a d h (zeroA A) pl t')
        (subExecA_decCont1_zero hPA ⟨7, by decide⟩ rfl))
      hsub hloc htgt
  · intro m' ih t'
    have h71 := registerNode_71_runsA hPA np w a d h (succA A m') pl t'
    have hdec7 :
      SubExecA A registerNode_72 (ZF171.VM.registers np (addA A t' (ofNatA A 4)) w a d h (zeroA A) (succA A m') pl)
      (.cont 1)
        (ZF171.VM.registers np (addA A t' (ofNatA A 4)) w a d h (zeroA A) m' pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₂ ⟨np, (addA A t' (ofNatA A 4)), w, a, d, h, (zeroA A), (succA A m'), pl⟩ m')]
      exact subExecA_decCont1_succ hPA rfl
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA h71
      (ProgramTree.subtree_append_node registerDAG registerNode_71 registerNode_72 5 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_71 registerNode_72 5 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hdec7
      (ProgramTree.subtree_append_node registerDAG registerNode_71 registerNode_72 5 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    have ih' := ih (addA A t' (ofNatA A 4))
    have hmul4 : addA A (addA A t' (ofNatA A 4)) (mulA A (ofNatA A 4) (succA A m')) =
        addA A t' (mulA A (ofNatA A 4) (succA A (succA A m'))) := by
      rw [(basicLaws_of_model hPA).mul_succ (ofNatA A 4) (succA A m'), pa_add_assoc hPA,
        pa_add_comm hPA (ofNatA A 4) (mulA A (ofNatA A 4) (succA A m'))]
    rw [hmul4] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

theorem registerNode_75_runsA (np t w a d h pl : A) :
    SubExecA A registerNode_75 (ZF171.VM.registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np (cISwA A (fstC A w) t) (sndC A w) a d h (zeroA A) (zeroA A) pl) := by
  have h26 := registerNode_26_runsA hPA np t w a d h pl
  have h57 := registerNode_57_runsA hPA np (sndC A w) a d h pl t (fstC A w) (zeroA A)
  have h73 := registerNode_73_runsA hPA np (sndC A w) a d h pl (pairC A t (fstC A w)) (zeroA A)
  simp only [pa_zero_add hPA] at h57 h73
  have hci : mulA A (ofNatA A 4) (succA A (pairC A t (fstC A w))) = cISwA A (fstC A w) t :=
    (basicLaws_of_model hPA).mul_succ (ofNatA A 4) (pairC A t (fstC A w))
  rw [hci] at h73
  have h74 : SubExecA A registerNode_74 (ZF171.VM.registers np t (sndC A w) a d h (fstC A w) (zeroA A) pl) .norm
      (ZF171.VM.registers np (cISwA A (fstC A w) t) (sndC A w) a d h (zeroA A) (zeroA A) pl) :=
    subExecA_nodeSeqContBrk1 hPA h57 h73
  exact subExecA_nodeSeqNorm hPA h26 h74

theorem registerNode_79_runsA (np t w a d h pl : A) :
    SubExecA A registerNode_79 (ZF171.VM.registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np t w a d (addA A h (fstC A pl)) (zeroA A) (zeroA A) (sndC A pl)) :=
  subExecA_nodeSeqNorm hPA (registerNode_45_runsA hPA np t w a d h pl)
    (registerNode_28_runsA hPA np t w a d (sndC A pl) h (fstC A pl) (zeroA A))

theorem registerNode_86_runsA (np t w a d h pl : A) :
    SubExecA A registerNode_86 (ZF171.VM.registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np (cISwA A t (addA A d (fstC A pl))) w a (addA A d (fstC A pl)) h
        (zeroA A) (zeroA A) (sndC A pl)) := by
  have h45 := registerNode_45_runsA hPA np t w a d h pl
  have h67 := registerNode_67_runsA hPA np t w a h (zeroA A) (sndC A pl) d (fstC A pl)
  have h87 : SubExecA A registerNode_85
      (ZF171.VM.registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np t w a (addA A d (fstC A pl)) h (zeroA A) (zeroA A) (sndC A pl)) :=
    subExecA_nodeSeqNorm hPA h45 h67
  have h69 := registerNode_69_runsA hPA np t w a (addA A d (fstC A pl)) h (sndC A pl)
  have h76 := registerNode_75_runsA hPA np (addA A d (fstC A pl)) (pairC A t w) a
    (addA A d (fstC A pl)) h (sndC A pl)
  rw [pa_fstC_pairC hPA, pa_sndC_pairC hPA] at h76
  have h85 : SubExecA A registerNode_76
      (ZF171.VM.registers np t w a (addA A d (fstC A pl)) h (zeroA A) (zeroA A) (sndC A pl)) .norm
      (ZF171.VM.registers np (cISwA A t (addA A d (fstC A pl))) w a (addA A d (fstC A pl)) h
        (zeroA A) (zeroA A) (sndC A pl)) :=
    subExecA_nodeSeqNorm hPA h69 h76
  exact subExecA_nodeSeqNorm hPA h87 h85

private theorem registerNode_81_runsA (np w d h pl : A) :
    ∀ t a s1 : A, SubExecA A registerNode_81 (ZF171.VM.registers np t w a d h s1 (zeroA A) pl) .norm
      (ZF171.VM.registers np (addA A t a) w (zeroA A) d h (addA A s1 a) (zeroA A) pl) := by
  intro t a s1
  convert OpenTuring.RegisterMachine.ModelTree.Loops.copyTwo
      (root := registerDAG) (fallback := fun _ => .halt) hPA
      registerDAG_wellFormed registerDAG_depths ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨6, by decide⟩
      (by decide) (by decide) (by decide) (ZF171.VM.registers np t w a d h s1 (zeroA A) pl) using 1 <;>
    first | rfl | (funext reg; match reg with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
      | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl)

theorem registerNode_83_runsA (np t w a d h pl : A) :
    SubExecA A registerNode_83 (ZF171.VM.registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np a (pairC A t w) a d h (zeroA A) (zeroA A) pl) := by
  have h65 := registerNode_59_runsA hPA np t w a d h pl
  have h87 := registerNode_81_runsA hPA np (pairC A t w) d h pl (zeroA A) a (zeroA A)
  have h48 := registerNode_47_runsA hPA np (addA A (zeroA A) a) (pairC A t w) d h (zeroA A) pl
    (zeroA A) (addA A (zeroA A) a)
  simp only [pa_zero_add hPA] at h87 h48
  have h88 :
    SubExecA A registerNode_82 (ZF171.VM.registers np (zeroA A) (pairC A t w) a d h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np a (pairC A t w) a d h (zeroA A) (zeroA A) pl) :=
    subExecA_nodeSeqNorm hPA h87 h48
  exact subExecA_nodeSeqNorm hPA h65 h88

theorem registerNode_141_runsA (np t w d h pl : A) :
    ∀ a s1 s2 : A, SubExecA A registerNode_141 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w (zeroA A) d h (addA A s1 a) (addA A s2 a) pl) := by
  intro a s1 s2
  convert OpenTuring.RegisterMachine.ModelTree.Loops.copyTwo
      (root := registerDAG) (fallback := fun _ => .halt) hPA
      registerDAG_wellFormed registerDAG_depths ⟨3, by decide⟩ ⟨7, by decide⟩ ⟨6, by decide⟩
      (by decide) (by decide) (by decide) (ZF171.VM.registers np t w a d h s1 s2 pl) using 1 <;>
    first | rfl | (funext reg; match reg with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
      | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl)

open Classical in
private theorem registerNode_144_runsA (np t w a d h s1 s2 pl : A) :
    SubExecA A registerNode_144 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np (if h = s1 then zeroA A else t) w a d (zeroA A) (zeroA A) s2 pl) := by
  by_cases heq : h = s1
  · rw [ite_eq_left heq]
    have h11 := (registerNode_11_runsA hPA np t w a d h s1 s2 pl).1 heq
    have hclr : SubExecA A registerNode_143 (ZF171.VM.registers np t w a d (zeroA A) (zeroA A) s2 pl) .norm
        (ZF171.VM.registers np (zeroA A) w a d (zeroA A) (zeroA A) s2 pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨np, t, w, a, d, (zeroA A), (zeroA A), s2, pl⟩ (zeroA A))]
      exact subExecA_clrDec hPA ⟨1, by decide⟩ _
    exact subExecA_nodeSeqNorm hPA h11 hclr
  · rw [ite_eq_right heq]
    exact subExecA_nodeLeftBrk1 ((registerNode_11_runsA hPA np t w a d h s1 s2 pl).2 heq)

private theorem registerNode_146_runsA (np t w a s1 s2 pl : A) :
    ∀ h d : A, SubExecA A registerNode_146 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w a (zeroA A) (addA A h d) s1 s2 pl) := by
  intro h d
  convert OpenTuring.RegisterMachine.ModelTree.Loops.transfer
      (root := registerDAG) (fallback := fun _ => .halt) hPA
      registerDAG_wellFormed registerDAG_depths ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)
      (ZF171.VM.registers np t w a d h s1 s2 pl) using 1 <;>
    first | rfl | (funext reg; match reg with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
      | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl)

open Classical in
theorem registerNode_148_runsA (np t w d h a pl : A) :
    SubExecA A registerNode_148 (ZF171.VM.registers np t w (zeroA A) d h a a pl)
      (if a = d then .norm else .brk 1)
      (ZF171.VM.registers np (if a = h then zeroA A else t) w (zeroA A) (zeroA A)
        (zeroA A) (zeroA A) (zeroA A) pl) := by
  have h141a := registerNode_144_runsA hPA np t w (zeroA A) d h a a pl
  have h19 := registerNode_19_runsA hPA np (if h = a then zeroA A else t) w (zeroA A) d (zeroA A) pl
    (zeroA A) (zeroA A) a
  have h143 := registerNode_146_runsA hPA np (if h = a then zeroA A else t) w (zeroA A)
    (addA A (zeroA A) a) (zeroA A) pl (zeroA A) d
  simp only [pa_zero_add hPA] at h19 h143
  have h141 : SubExecA A registerNode_145
      (ZF171.VM.registers np t w (zeroA A) d h a a pl) .norm
      (ZF171.VM.registers np (if h = a then zeroA A else t) w (zeroA A) d (zeroA A) a (zeroA A) pl) :=
    subExecA_nodeSeqNorm hPA h141a h19
  have hha : (if h = a then zeroA A else t) = (if a = h then zeroA A else t) := by
    by_cases hh : a = h <;> simp [hh, Ne.symm]
  rw [hha] at h141 h143
  have h11 :=
    registerNode_11_runsA hPA np (if a = h then zeroA A else t) w (zeroA A) (zeroA A) d a (zeroA A) pl
  by_cases had : a = d
  · rw [ite_eq_left had]
    exact subExecA_nodeSeqNorm hPA h141 (subExecA_nodeSeqNorm hPA h143 (h11.1 had.symm))
  · rw [ite_eq_right had]
    exact subExecA_nodeSeqBrk hPA (by decide) h141
      (subExecA_nodeSeqBrk hPA (by decide) h143 (h11.2 (Ne.symm had)))

end RecordDAGA

end ZF171.Internal
