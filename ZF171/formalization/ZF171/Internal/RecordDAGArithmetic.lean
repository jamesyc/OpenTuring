/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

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
      ∃ len a b : A, ArithRMReaches A ((registerDAG.programWithFallback id (fun _ => .halt))) len a b ⟨k₀, r₀⟩ ⟨tgt, r₁⟩ := by
  constructor
  · rintro ⟨s₁, s₂, len, a, b, h1, h2, hreach⟩
    have hs1 : s₁ = ⟨k₀, r₀⟩ := pa_encodeRMState_inj hPA h1.symm
    have hs2 : s₂ = ⟨tgt, r₁⟩ := pa_encodeRMState_inj hPA h2.symm
    subst hs1; subst hs2
    exact ⟨len, a, b, hreach⟩
  · rintro ⟨len, a, b, hreach⟩
    exact ⟨⟨k₀, r₀⟩, ⟨tgt, r₁⟩, len, a, b, rfl, rfl, hreach⟩

theorem subReachesRegsA_trans {k₀ k₁ k₂ : Fin registerDAG.size} {r₀ r₁ r₂ : Fin registerCount → A}
    (h1 : SubReachesRegsA A k₀ k₁ r₀ r₁) (h2 : SubReachesRegsA A k₁ k₂ r₁ r₂) :
    SubReachesRegsA A k₀ k₂ r₀ r₂ := by
  rcases (subReachesRegsA_iff hPA).mp h1 with ⟨len1, a1, b1, hr1⟩
  rcases (subReachesRegsA_iff hPA).mp h2 with ⟨len2, a2, b2, hr2⟩
  rcases arithRMReaches_trans hPA ((registerDAG.programWithFallback id (fun _ => .halt))) hr1 hr2 with ⟨a, b, hr⟩
  exact (subReachesRegsA_iff hPA).mpr ⟨addA A len1 len2, a, b, hr⟩

theorem subReachesRegsA_of_subExecA {u : OpenTuring.RegisterMachine.ProgramTree registerCount} {ex : ProgramTree.Exit}
    {r₀ r₁ : Fin registerCount → A} (hsub_ex : SubExecA A u r₀ ex r₁)
    {pref : List Bool} {k₀ tgt : Fin registerDAG.size}
    (hsub : ProgramTree.subtree registerDAG pref = some u)
    (hloc : registerDAG.locate pref 0 = some k₀.val)
    (htgt : ProgramTree.exitTarget registerDAG pref ex = some tgt) :
    SubReachesRegsA A k₀ tgt r₀ r₁ := by
  cases ex with
  | halt => simp [ProgramTree.exitTarget] at htgt
  | norm => exact (subReachesRegsA_iff hPA).mpr (hsub_ex pref k₀ hsub hloc tgt htgt)
  | brk _ => exact (subReachesRegsA_iff hPA).mpr (hsub_ex pref k₀ hsub hloc tgt htgt)
  | cont _ => exact (subReachesRegsA_iff hPA).mpr (hsub_ex pref k₀ hsub hloc tgt htgt)
  | contBrk _ => exact (subReachesRegsA_iff hPA).mpr (hsub_ex pref k₀ hsub hloc tgt htgt)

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

private theorem pa_definableFun1_sub_f {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => subA A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_sub hPA) hf hg

private theorem pa_definableFun1_tri_f {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun x => triA A (f x)) :=
  (pa_definableFun1_tri hPA).comp hf

private theorem pa_definableFun1_cFstA_f {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun x => cFstA A (f x)) :=
  (pa_definableFun1_cFst hPA).comp hf

private theorem pa_definableFun1_cSndA_f {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun x => cSndA A (f x)) :=
  (pa_definableFun1_cSnd hPA).comp hf

private theorem pa_sub_zero (x : A) : subA A x (zeroA A) = x :=
  pa_sub_eq_of_add_eq hPA (pa_zero_add hPA x)

private theorem pa_lt_of_lt_of_le {x y z : A} (h1 : ltA A x y) (h2 : leA A y z) : ltA A x z := by
  rcases h1 with ⟨a, rfl⟩
  rcases h2 with ⟨b, rfl⟩
  exact ⟨addA A a b, by rw [pa_add_assoc hPA, pa_succ_add hPA]⟩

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
  intro pref k₀ hsub hloc tgt htgt
  -- Note `k` unused; induct on `s2` generalizing `s1`
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun s2 => ∀ s1 : A, SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t w a d h s1 s2 pl)
      (ZF171.VM.registers np t w a d h (addA A s1 s2) (zeroA A) pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a)
      (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a)
      (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA))
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const pl)
  refine (Definable1.induction hPA hP ?_ ?_) s2 s1
  · intro s1'
    rw [(basicLaws_of_model hPA).add_zero]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨7, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih s1'
    have hdec7 : SubExecA A registerNode_17 (ZF171.VM.registers np t w a d h s1' (succA A m) pl) .norm
        (ZF171.VM.registers np t w a d h s1' m pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₂ ⟨np, t, w, a, d, h, s1', (succA A m), pl⟩ m)]
      exact subExecA_decSucc hPA rfl
    have hinc6 : SubExecA A registerNode_18 (ZF171.VM.registers np t w a d h s1' m pl) (.cont 1)
        (ZF171.VM.registers np t w a d h (succA A s1') m pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨np, t, w, a, d, h, s1', m, pl⟩ (succA A s1'))]
      exact subExecA_incContinue hPA ⟨6, by decide⟩ 1 _
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec7
      (ProgramTree.subtree_append_node registerDAG registerNode_17 registerNode_18 2 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_17 registerNode_18 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hinc6
      (ProgramTree.subtree_append_node registerDAG registerNode_17 registerNode_18 2 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    have ih' := ih (succA A s1')
    rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

private theorem registerNode_25_runsA (np t a d h s1 pl : A) (w s2 : A) :
    SubExecA A registerNode_25 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t (addA A w s2) a d h s1 (zeroA A) pl) := by
  intro pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun s2 => ∀ w : A, SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t w a d h s1 s2 pl)
      (ZF171.VM.registers np t (addA A w s2) a d h s1 (zeroA A) pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (pa_definableFun1_cSnd hPA)
        (DefinableFun1.const a)
      (DefinableFun1.const d) (DefinableFun1.const h) (DefinableFun1.const s1)
      (pa_definableFun1_cFst hPA) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t)
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA))
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const s1) (DefinableFun1.const (zeroA A)) (DefinableFun1.const pl)
  refine (Definable1.induction hPA hP ?_ ?_) s2 w
  · intro w'
    rw [(basicLaws_of_model hPA).add_zero]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨7, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih w'
    have hdec7 : SubExecA A registerNode_17 (ZF171.VM.registers np t w' a d h s1 (succA A m) pl) .norm
        (ZF171.VM.registers np t w' a d h s1 m pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₂ ⟨np, t, w', a, d, h, s1, (succA A m), pl⟩ m)]
      exact subExecA_decSucc hPA rfl
    have hinc2 : SubExecA A registerNode_24 (ZF171.VM.registers np t w' a d h s1 m pl) (.cont 1)
        (ZF171.VM.registers np t (succA A w') a d h s1 m pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .stack ⟨np, t, w', a, d, h, s1, m, pl⟩ (succA A w'))]
      exact subExecA_incContinue hPA ⟨2, by decide⟩ 1 _
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec7
      (ProgramTree.subtree_append_node registerDAG registerNode_17 registerNode_24 2 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_17 registerNode_24 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hinc2
      (ProgramTree.subtree_append_node registerDAG registerNode_17 registerNode_24 2 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    have ih' := ih (succA A w')
    rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

private theorem registerNode_28_runsA (np t w a d pl : A) (h s1 s2 : A) :
    SubExecA A registerNode_28 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w a d (addA A h s1) (zeroA A) s2 pl) := by
  intro pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun s1 => ∀ h : A, SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t w a d h s1 s2 pl)
      (ZF171.VM.registers np t w a d (addA A h s1) (zeroA A) s2 pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a)
      (DefinableFun1.const d) (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA)
      (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a)
      (DefinableFun1.const d)
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA))
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const s2) (DefinableFun1.const pl)
  refine (Definable1.induction hPA hP ?_ ?_) s1 h
  · intro h'
    rw [(basicLaws_of_model hPA).add_zero]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨6, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih h'
    have hdec6 : SubExecA A registerNode_1 (ZF171.VM.registers np t w a d h' (succA A m) s2 pl) .norm
        (ZF171.VM.registers np t w a d h' m s2 pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨np, t, w, a, d, h', (succA A m), s2, pl⟩ m)]
      exact subExecA_decSucc hPA rfl
    have hinc5 : SubExecA A registerNode_27 (ZF171.VM.registers np t w a d h' m s2 pl) (.cont 1)
        (ZF171.VM.registers np t w a d (succA A h') m s2 pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .hypothesis ⟨np, t, w, a, d, h', m, s2, pl⟩ (succA A h'))]
      exact subExecA_incContinue hPA ⟨5, by decide⟩ 1 _
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec6
      (ProgramTree.subtree_append_node registerDAG registerNode_1 registerNode_27 2 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_1 registerNode_27 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hinc5
      (ProgramTree.subtree_append_node registerDAG registerNode_1 registerNode_27 2 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    have ih' := ih (succA A h')
    rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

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

private theorem registerNode_23_leA (np t a d_r h pl : A) :
    ∀ k c s2 : A, leA A k c →
      SubExecA A registerNode_23 (ZF171.VM.registers np t k a d_r h c s2 pl) .norm
        (ZF171.VM.registers np t (zeroA A) a d_r h (subA A c k) (addA A s2 k) pl) := by
  intro k c s2 hle pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun k => ∀ cs : A, leA A k (cFstA A cs) → SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t k a d_r h (cFstA A cs) (cSndA A cs) pl)
      (ZF171.VM.registers np t (zeroA A) a d_r h (subA A (cFstA A cs) k) (addA A (cSndA A cs) k) pl)) := by
    let fk : A → A := cFstA A
    let fcs : A → A := cSndA A
    let fc : A → A := fun u => cFstA A (fcs u)
    let fs2 : A → A := fun u => cSndA A (fcs u)
    have hfk : DefinableFun1 A fk := pa_definableFun1_cFst hPA
    have hfcs : DefinableFun1 A fcs := pa_definableFun1_cSnd hPA
    have hfc : DefinableFun1 A fc := pa_definableFun1_cFstA_f hPA hfcs
    have hfs2 : DefinableFun1 A fs2 := pa_definableFun1_cSndA_f hPA hfcs
    have hle_def : Definable1 A (fun u => leA A (fk u) (fc u)) := Definable1.le_funs hfk hfc
    have hr := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) hfk (DefinableFun1.const a)
      (DefinableFun1.const d_r) (DefinableFun1.const h) hfc hfs2 (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const (zeroA A))
        (DefinableFun1.const a)
      (DefinableFun1.const d_r) (DefinableFun1.const h)
      (pa_definableFun1_sub_f hPA hfc hfk) (pa_definableFun1_add_f hfs2 hfk)
        (DefinableFun1.const pl)
    exact pa_definable1_all' hPA (hle_def.imp hr)
  have hmain := (Definable1.induction hPA hP ?_ ?_) k (cPairA A c s2)
  · simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at hmain
    exact hmain hle
  · intro cs _
    rw [pa_sub_zero hPA, (basicLaws_of_model hPA).add_zero]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨2, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih cs hle'
    have hpos : ltA A (zeroA A) (succA A m) := (pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA m)
    have hlt_c : ltA A (zeroA A) (cFstA A cs) := pa_lt_of_lt_of_le hPA hpos hle'
    rcases pa_cases hPA (cFstA A cs) with hzc | ⟨c'', hc''⟩
    · rw [hzc] at hlt_c; exact absurd hlt_c (pa_not_lt_zero hPA _)
    · have hle'' : leA A m c'' := by
        rcases hle' with ⟨d', hd'⟩
        exact ⟨d', (basicLaws_of_model hPA).succ_inj (by rw [← pa_succ_add hPA, hd', hc''])⟩
      have hdec2 :
        SubExecA A registerNode_14 (ZF171.VM.registers np t (succA A m) a d_r h (cFstA A cs) (cSndA A cs) pl) .norm
          (ZF171.VM.registers np t m a d_r h (cFstA A cs) (cSndA A cs) pl) := by
        dsimp only [ZF171.VM.registers]
        rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .stack ⟨np, t, (succA A m), a, d_r, h, (cFstA A cs), (cSndA A cs), pl⟩ m)]
        exact subExecA_decSucc hPA rfl
      have h23 :
        SubExecA A registerNode_22 (ZF171.VM.registers np t m a d_r h (cFstA A cs) (cSndA A cs) pl) (.cont 1)
          (ZF171.VM.registers np t m a d_r h c'' (succA A (cSndA A cs)) pl) := by
        rw [hc'']
        exact registerNode_22_step_succA hPA np t m a d_r h c'' (cSndA A cs) pl
      rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
        ⟨rPC, hrLoc, _, hrTgt⟩
      have h1 := subReachesRegsA_of_subExecA hPA hdec2
        (ProgramTree.subtree_append_node registerDAG registerNode_14 registerNode_22 6 pref hsub).1
        (ProgramTree.locate_subtree_node registerDAG registerNode_14 registerNode_22 6 pref 0 k₀.val hsub hloc).1 hrTgt
      have h2 := subReachesRegsA_of_subExecA hPA h23
        (ProgramTree.subtree_append_node registerDAG registerNode_14 registerNode_22 6 pref hsub).2 hrLoc
        (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
      have ih' := ih (cPairA A c'' (succA A (cSndA A cs))) (by
        simpa [cFstA, cSndA, pa_cUnpair_cPair hPA] using hle'')
      simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at ih'
      have hsub_eq : subA A (cFstA A cs) (succA A m) = subA A c'' m := by
        rw [hc'']
        have hs1 : addA A (succA A m) (subA A c'' m) = succA A c'' := by
          rw [pa_succ_add hPA, pa_add_sub_of_le hle'']
        exact pa_sub_eq_of_add_eq hPA hs1
      have hadd_eq : addA A (succA A (cSndA A cs)) m = addA A (cSndA A cs) (succA A m) := by
        rw [pa_succ_add hPA, (basicLaws_of_model hPA).add_succ]
      rw [hsub_eq, ← hadd_eq]
      exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

private theorem registerNode_23_step_diag_reachesA (np t a d_r h pl : A)
    {pref : List Bool} {k₀ tgt : Fin registerDAG.size}
    (hsub : ProgramTree.subtree registerDAG pref = some registerNode_23)
    (hloc : registerDAG.locate pref 0 = some k₀.val)
    (_htgt : ProgramTree.exitTarget registerDAG pref .norm = some tgt) :
    ∀ c s2 k' r1 r2 : A,
      SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t k' a d_r h (addA A (addA A c s2) (ofNatA A 1)) (zeroA A) pl)
        (ZF171.VM.registers np t (zeroA A) a d_r h r1 r2 pl) →
      SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t (addA A k' (addA A c (ofNatA A 1))) a d_r h c s2 pl)
        (ZF171.VM.registers np t (zeroA A) a d_r h r1 r2 pl) := by
  intro c s2 k' r1 r2 hnext'
  have hP : Definable1 A (fun c => ∀ u : A,
      SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t (cSndA A u) a d_r h (addA A (addA A c (cFstA A u)) (ofNatA A 1))
          (zeroA A) pl)
        (ZF171.VM.registers np t (zeroA A) a d_r h r1 r2 pl) →
      SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t (addA A (cSndA A u) (addA A c (ofNatA A 1))) a d_r h c (cFstA A u) pl)
        (ZF171.VM.registers np t (zeroA A) a d_r h r1 r2 pl)) := by
    let fc : A → A := cFstA A
    let fu : A → A := cSndA A
    let fs2 : A → A := fun x => cFstA A (fu x)
    let fk' : A → A := fun x => cSndA A (fu x)
    have hfc : DefinableFun1 A fc := pa_definableFun1_cFst hPA
    have hfu : DefinableFun1 A fu := pa_definableFun1_cSnd hPA
    have hfs2 : DefinableFun1 A fs2 := pa_definableFun1_cFstA_f hPA hfu
    have hfk' : DefinableFun1 A fk' := pa_definableFun1_cSndA_f hPA hfu
    have h_next := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) hfk'
      (DefinableFun1.const a) (DefinableFun1.const d_r) (DefinableFun1.const h)
      (pa_definableFun1_add_f (pa_definableFun1_add_f hfc hfs2) (DefinableFun1.const (ofNatA A 1)))
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const (zeroA A))
      (DefinableFun1.const a) (DefinableFun1.const d_r) (DefinableFun1.const h)
      (DefinableFun1.const r1) (DefinableFun1.const r2) (DefinableFun1.const pl)
    have h_cur := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t)
      (pa_definableFun1_add_f hfk' (pa_definableFun1_add_f hfc (DefinableFun1.const (ofNatA A 1))))
      (DefinableFun1.const a) (DefinableFun1.const d_r) (DefinableFun1.const h)
      hfc hfs2 (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const (zeroA A))
      (DefinableFun1.const a) (DefinableFun1.const d_r) (DefinableFun1.const h)
      (DefinableFun1.const r1) (DefinableFun1.const r2) (DefinableFun1.const pl)
    exact pa_definable1_all' hPA (h_next.imp h_cur)
  have hmain := (Definable1.induction hPA hP ?_ ?_) c (cPairA A s2 k')
  · simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at hmain
    exact hmain hnext'
  · intro u hnx
    have hadd_eq : addA A (cSndA A u) (addA A (zeroA A) (ofNatA A 1)) = succA A (cSndA A u) := by
      rw [pa_zero_add hPA, show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ,
        (basicLaws_of_model hPA).add_zero]
    have hdec2 : SubExecA A registerNode_14
        (ZF171.VM.registers np t (addA A (cSndA A u) (addA A (zeroA A) (ofNatA A 1))) a d_r h (zeroA A)
          (cFstA A u) pl) .norm
        (ZF171.VM.registers np t (cSndA A u) a d_r h (zeroA A) (cFstA A u) pl) := by
      dsimp only [ZF171.VM.registers]
      rw [hadd_eq,
        ← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .stack ⟨np, t, (succA A (cSndA A u)), a, d_r, h, (zeroA A), (cFstA A u), pl⟩ (cSndA A u))]
      exact subExecA_decSucc hPA rfl
    have h23 := registerNode_22_step_zeroA hPA np t (cSndA A u) a d_r h (cFstA A u) pl
    have hsuc_eq : succA A (cFstA A u) = addA A (addA A (zeroA A) (cFstA A u)) (ofNatA A 1) := by
      rw [pa_zero_add hPA, show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ,
        (basicLaws_of_model hPA).add_zero]
    rw [hsuc_eq] at h23
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec2
      (ProgramTree.subtree_append_node registerDAG registerNode_14 registerNode_22 6 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_14 registerNode_22 6 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA h23
      (ProgramTree.subtree_append_node registerDAG registerNode_14 registerNode_22 6 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 hnx)
  · intro m ih u hnx
    have hadd_eq : addA A (cSndA A u) (addA A (succA A m) (ofNatA A 1)) =
        succA A (addA A (cSndA A u) (addA A m (ofNatA A 1))) := by
      rw [pa_succ_add hPA, (basicLaws_of_model hPA).add_succ]
    have hdec2 : SubExecA A registerNode_14
        (ZF171.VM.registers np t (addA A (cSndA A u) (addA A (succA A m) (ofNatA A 1))) a d_r h (succA A m)
          (cFstA A u) pl) .norm
        (ZF171.VM.registers np t (addA A (cSndA A u) (addA A m (ofNatA A 1))) a d_r h (succA A m)
          (cFstA A u) pl) := by
      dsimp only [ZF171.VM.registers]
      rw [hadd_eq,
        ← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .stack ⟨np, t, (succA A (addA A (cSndA A u) (addA A m (ofNatA A 1)))), a, d_r, h, (succA A m), (cFstA A u), pl⟩ (addA A (cSndA A u) (addA A m (ofNatA A 1))))]
      exact subExecA_decSucc hPA rfl
    have h23 :=
      registerNode_22_step_succA hPA np t (addA A (cSndA A u) (addA A m (ofNatA A 1))) a d_r h m
      (cFstA A u) pl
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec2
      (ProgramTree.subtree_append_node registerDAG registerNode_14 registerNode_22 6 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_14 registerNode_22 6 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA h23
      (ProgramTree.subtree_append_node registerDAG registerNode_14 registerNode_22 6 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    let u' := cPairA A (succA A (cFstA A u)) (cSndA A u)
    have hcs' : addA A m (succA A (cFstA A u)) = addA A (succA A m) (cFstA A u) := by
      rw [(basicLaws_of_model hPA).add_succ, pa_succ_add hPA]
    have ih' := ih u' (by
      simp only [u', cFstA, cSndA, pa_cUnpair_cPair hPA] at hnx hcs' ⊢
      rw [hcs']
      exact hnx)
    simp only [u', cFstA, cSndA, pa_cUnpair_cPair hPA] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

private theorem registerNode_23_diagA (np t a d_r h pl : A) (w : A) :
    SubExecA A registerNode_23 (ZF171.VM.registers np t w a d_r h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np t (zeroA A) a d_r h (fstC A w) (sndC A w) pl) := by
  let x := fstC A w
  let y := sndC A w
  have hw_eq : w = pairC A x y := (pa_pairC_unpairC hPA w).symm
  have hxy : addA A (triA A (addA A x y)) y = w := by
    rw [hw_eq, pairC, cPairA, pa_add_comm hPA y x]
  intro pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun t_rem => ∀ d : A, addA A d t_rem = addA A x y →
      SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t (addA A (subA A (triA A (addA A x y)) (triA A d)) y) a d_r h d (zeroA A) pl)
        (ZF171.VM.registers np t (zeroA A) a d_r h x y pl)) := by
    let ft : A → A := cFstA A
    let fd : A → A := cSndA A
    have hft : DefinableFun1 A ft := pa_definableFun1_cFst hPA
    have hfd : DefinableFun1 A fd := pa_definableFun1_cSnd hPA
    have heq := Definable1.eq_const_right (c := addA A x y) (pa_definableFun1_add_f hfd hft)
    have hr := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t)
      (pa_definableFun1_add_f
        (pa_definableFun1_sub_f hPA (DefinableFun1.const (triA A (addA A x y)))
          (pa_definableFun1_tri_f hPA hfd))
        (DefinableFun1.const y))
      (DefinableFun1.const a) (DefinableFun1.const d_r) (DefinableFun1.const h)
      hfd (DefinableFun1.const (zeroA A)) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const (zeroA A))
      (DefinableFun1.const a) (DefinableFun1.const d_r) (DefinableFun1.const h)
      (DefinableFun1.const x) (DefinableFun1.const y) (DefinableFun1.const pl)
    exact pa_definable1_all' hPA (heq.imp hr)
  have hmain := (Definable1.induction hPA hP ?_ ?_) (addA A x y) (zeroA A) (pa_zero_add hPA _)
  · simpa [pa_tri_zero hPA, pa_sub_zero hPA, hxy] using hmain
  · intro d hd
    rw [(basicLaws_of_model hPA).add_zero] at hd
    rw [hd, pa_sub_eq_of_add_eq hPA ((basicLaws_of_model hPA).add_zero (triA A (addA A x y))), pa_zero_add hPA]
    have hle : leA A y (addA A x y) := ⟨x, by rw [pa_add_comm hPA]⟩
    have h24le := registerNode_23_leA hPA np t a d_r h pl y (addA A x y) (zeroA A) hle
    have hsub_xy : subA A (addA A x y) y = x := pa_sub_eq_of_add_eq hPA (pa_add_comm hPA y x)
    rw [hsub_xy, pa_zero_add hPA] at h24le
    exact subReachesRegsA_of_subExecA hPA h24le hsub hloc htgt
  · intro m ih d hd
    have hd_succ : addA A (succA A d) m = addA A x y := by
      rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]; exact hd
    have hle_succ : leA A (succA A d) (addA A x y) := ⟨m, hd_succ⟩
    have htri_le : leA A (triA A (succA A d)) (triA A (addA A x y)) := pa_tri_mono hPA hle_succ
    let rem := subA A (triA A (addA A x y)) (triA A (succA A d))
    have htri_sum : addA A (triA A (succA A d)) rem = triA A (addA A x y) :=
      pa_add_sub_of_le htri_le
    have hsub_d : subA A (triA A (addA A x y)) (triA A d) = addA A (succA A d) rem := by
      apply pa_sub_eq_of_add_eq hPA
      rw [← htri_sum, pa_tri_succ hPA, pa_add_assoc hPA]
    have hk_eq : addA A (subA A (triA A (addA A x y)) (triA A d)) y =
        addA A (addA A rem y) (addA A d (ofNatA A 1)) := by
      have hsuc : succA A d = addA A d (ofNatA A 1) := by
        rw [show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]
      rw [hsub_d, hsuc, pa_add_assoc hPA, pa_add_comm hPA (addA A d (ofNatA A 1)) (addA A rem y)]
    have hih : SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t (addA A rem y) a d_r h (addA A (addA A d (zeroA A)) (ofNatA A 1))
          (zeroA A) pl)
        (ZF171.VM.registers np t (zeroA A) a d_r h x y pl) := by
      have hs1 : addA A (addA A d (zeroA A)) (ofNatA A 1) = succA A d := by
        rw [(basicLaws_of_model hPA).add_zero, show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ,
          (basicLaws_of_model hPA).add_zero]
      rw [hs1]
      exact ih (succA A d) hd_succ
    rw [hk_eq]
    exact registerNode_23_step_diag_reachesA hPA np t a d_r h pl hsub hloc htgt d (zeroA A)
      (addA A rem y) x y hih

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

private theorem pa_definable1_all2' {P : A → A → A → Prop}
    (hP : Definable1 A (fun u => P (cFstA A u) (cFstA A (cSndA A u)) (cSndA A (cSndA A u)))) :
    Definable1 A (fun m => ∀ x y : A, P m x y) := by
  have h1 : Definable1 A (fun m => ∀ p : A, P m (cFstA A p) (cSndA A p)) :=
    pa_definable1_all' hPA hP
  refine Definable1.equiv (fun m => ?_) h1
  constructor
  · intro h p
    exact h (cFstA A p) (cSndA A p)
  · intro h x y
    simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA] using h (cPairA A x y)

private theorem pa_definable1_all3' {P : A → A → A → A → Prop}
    (hP : Definable1 A (fun u =>
      P (cFstA A u) (cFstA A (cSndA A u))
        (cFstA A (cSndA A (cSndA A u))) (cSndA A (cSndA A (cSndA A u))))) :
    Definable1 A (fun m => ∀ x y z : A, P m x y z) := by
  have h1 : Definable1 A (fun m => ∀ p : A,
      P m (cFstA A p) (cFstA A (cSndA A p)) (cSndA A (cSndA A p))) :=
    pa_definable1_all' hPA hP
  refine Definable1.equiv (fun m => ?_) h1
  constructor
  · intro h p
    exact h (cFstA A p) (cFstA A (cSndA A p)) (cSndA A (cSndA A p))
  · intro h x y z
    simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA] using h (cPairA A x (cPairA A y z))

omit hPA in
private theorem pa_definableFun1_mul_f {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => mulA A (f x) (g x)) :=
  DefinableFun1.app2 DefinableFun2.mul hf hg

-- `registerNode_36 .. registerNode_50`: pop/fetch next proof-word code from `(np, pl)` to `(a, pl')`
private theorem registerNode_36_runsA (t w a d h pl : A) :
    ∀ np s1 s2 : A, SubExecA A registerNode_36 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers (zeroA A) t w a d h (addA A s1 np) (addA A s2 np) pl) := by
  intro np s1 s2 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun np => ∀ s1 s2 : A, SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t w a d h s1 s2 pl)
      (ZF171.VM.registers (zeroA A) t w a d h (addA A s1 np) (addA A s2 np) pl)) := by
    refine pa_definable1_all2' hPA ?_
    have hm : DefinableFun1 A (fun u => cFstA A u) := pa_definableFun1_cFst hPA
    have hs1 : DefinableFun1 A (fun u => cFstA A (cSndA A u)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hpl : DefinableFun1 A (fun u => cSndA A (cSndA A u)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      hm (DefinableFun1.const t) (DefinableFun1.const w) (DefinableFun1.const a)
      (DefinableFun1.const d) (DefinableFun1.const h) hs1 hpl (DefinableFun1.const pl)
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_add_f hs1 hm) (pa_definableFun1_add_f hpl hm) (DefinableFun1.const pl)
  refine (Definable1.induction hPA hP ?_ ?_) np s1 s2
  · intro s1' s2'
    rw [(basicLaws_of_model hPA).add_zero, (basicLaws_of_model hPA).add_zero]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨0, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih s1' s2'
    have hdec0 : SubExecA A registerNode_33 (ZF171.VM.registers (succA A m) t w a d h s1' s2' pl) .norm
        (ZF171.VM.registers m t w a d h s1' s2' pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .candidate ⟨(succA A m), t, w, a, d, h, s1', s2', pl⟩ m)]
      exact subExecA_decSucc hPA rfl
    have hinc7 : SubExecA A registerNode_34 (ZF171.VM.registers m t w a d h s1' s2' pl) .norm
        (ZF171.VM.registers m t w a d h s1' (succA A s2') pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₂ ⟨m, t, w, a, d, h, s1', s2', pl⟩ (succA A s2'))]
      exact subExecA_inc hPA ⟨7, by decide⟩ _
    have hinc6 : SubExecA A registerNode_21 (ZF171.VM.registers m t w a d h s1' (succA A s2') pl) (.cont 2)
        (ZF171.VM.registers m t w a d h (succA A s1') (succA A s2') pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨m, t, w, a, d, h, s1', (succA A s2'), pl⟩ (succA A s1'))]
      exact subExecA_incContinue hPA ⟨6, by decide⟩ 2 _
    have h37 : SubExecA A registerNode_35 (ZF171.VM.registers m t w a d h s1' s2' pl) (.cont 1)
        (ZF171.VM.registers m t w a d h (succA A s1') (succA A s2') pl) :=
      subExecA_nodeSeqContEsc hPA hinc7 hinc6
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec0
      (ProgramTree.subtree_append_node registerDAG registerNode_33 registerNode_35 3 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_33 registerNode_35 3 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA h37
      (ProgramTree.subtree_append_node registerDAG registerNode_33 registerNode_35 3 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    have ih' := ih (succA A s1') (succA A s2')
    rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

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

private theorem registerNode_42_step_succA (np t w a d h c s2 k r1 r2 : A)
    {pref : List Bool} {k₀ tgt : Fin registerDAG.size}
    (hsub : ProgramTree.subtree registerDAG pref = some registerNode_42)
    (hloc : registerDAG.locate pref 0 = some k₀.val)
    (_htgt : ProgramTree.exitTarget registerDAG pref .norm = some tgt)
    (ih : SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t w a d h c (succA A s2) k)
      (ZF171.VM.registers np t w a d h r1 r2 (zeroA A))) :
    SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t w a d h (succA A c) s2 (succA A k))
      (ZF171.VM.registers np t w a d h r1 r2 (zeroA A)) := by
  have hdec8 : SubExecA A registerNode_31 (ZF171.VM.registers np t w a d h (succA A c) s2 (succA A k)) .norm
      (ZF171.VM.registers np t w a d h (succA A c) s2 k) := by
    dsimp only [ZF171.VM.registers]
    rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .pending ⟨np, t, w, a, d, h, (succA A c), s2, (succA A k)⟩ k)]
    exact subExecA_decSucc hPA rfl
  have h22 := registerNode_22_step_succA hPA np t w a d h c s2 k
  rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
    ⟨rPC, hrLoc, _, hrTgt⟩
  have h1 := subReachesRegsA_of_subExecA hPA hdec8
    (ProgramTree.subtree_append_node registerDAG registerNode_31 registerNode_22 6 pref hsub).1
    (ProgramTree.locate_subtree_node registerDAG registerNode_31 registerNode_22 6 pref 0 k₀.val hsub hloc).1 hrTgt
  have h2 := subReachesRegsA_of_subExecA hPA h22
    (ProgramTree.subtree_append_node registerDAG registerNode_31 registerNode_22 6 pref hsub).2 hrLoc
    (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
  exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih)

set_option maxHeartbeats 500000 in
private theorem registerNode_42_leA (np t w a d h : A) :
    ∀ k c s2 : A, leA A k c →
      SubExecA A registerNode_42 (ZF171.VM.registers np t w a d h c s2 k) .norm
        (ZF171.VM.registers np t w a d h (subA A c k) (addA A s2 k) (zeroA A)) := by
  intro k c s2 hk pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun k => ∀ cs : A, leA A k (cFstA A cs) →
      SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t w a d h (cFstA A cs) (cSndA A cs) k)
        (ZF171.VM.registers np t w a d h (subA A (cFstA A cs) k) (addA A (cSndA A cs) k) (zeroA A))) := by
    refine pa_definable1_all' hPA ?_
    have hfk : DefinableFun1 A (fun u => cFstA A u) := pa_definableFun1_cFst hPA
    have hfc : DefinableFun1 A (fun u => cFstA A (cSndA A u)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfs2 : DefinableFun1 A (fun u => cSndA A (cSndA A u)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have reach := pa_definable1_subReachesRegsA hPA k₀ tgt
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h) hfc hfs2 hfk
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
        (pa_definableFun1_sub_f hPA hfc hfk) (pa_definableFun1_add_f hfs2 hfk)
        (DefinableFun1.const (zeroA A))
    exact (Definable1.le_funs hfk hfc).imp reach
  have hmain := (Definable1.induction hPA hP ?_ ?_) k (cPairA A c s2)
  · have hk' : leA A k (cFstA A (cPairA A c s2)) := by
      simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA] using hk
    simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA] using hmain hk'
  · intro cs _
    rw [pa_sub_zero hPA, (basicLaws_of_model hPA).add_zero]
    exact subReachesRegsA_of_subExecA hPA
      (registerNode_42_zeroA hPA np t w a d h (cFstA A cs) (cSndA A cs)) hsub hloc htgt
  · intro m ih cs hm
    rcases pa_cases hPA (cFstA A cs) with hcz | ⟨c', hc'⟩
    · exfalso
      rw [hcz] at hm
      exact (basicLaws_of_model hPA).succ_ne_zero m (pa_le_antisymm hPA hm (pa_zero_le hPA _))
    · have hm' : leA A m c' := by
        rcases hm with ⟨d', hd'⟩
        exact ⟨d', (basicLaws_of_model hPA).succ_inj (by rw [← pa_succ_add hPA, hd', hc'])⟩
      have ih' := ih (cPairA A c' (succA A (cSndA A cs)))
      simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at ih'
      have ih'' := ih' hm'
      have hc_eq : ZF171.VM.registers np t w a d h (succA A c') (cSndA A cs) (succA A m) =
          ZF171.VM.registers np t w a d h (cFstA A cs) (cSndA A cs) (succA A m) := by rw [hc']
      rw [← hc_eq]
      refine registerNode_42_step_succA hPA np t w a d h c' (cSndA A cs) m
        (subA A (cFstA A cs) (succA A m)) (addA A (cSndA A cs) (succA A m))
        hsub hloc htgt ?_
      have hsub_eq : subA A (cFstA A cs) (succA A m) = subA A c' m := by
        rw [hc']
        have hs1 : addA A (succA A m) (subA A c' m) = succA A c' := by
          rw [pa_succ_add hPA, pa_add_sub_of_le hm']
        exact pa_sub_eq_of_add_eq hPA hs1
      have hadd_eq : addA A (succA A (cSndA A cs)) m = addA A (cSndA A cs) (succA A m) := by
        rw [pa_succ_add hPA, (basicLaws_of_model hPA).add_succ]
      rw [hsub_eq, ← hadd_eq]
      exact ih''

private theorem registerNode_42_step_diag_reachesA (np t w a d h : A)
    {pref : List Bool} {k₀ tgt : Fin registerDAG.size}
    (hsub : ProgramTree.subtree registerDAG pref = some registerNode_42)
    (hloc : registerDAG.locate pref 0 = some k₀.val)
    (htgt : ProgramTree.exitTarget registerDAG pref .norm = some tgt) :
    ∀ c s2 k' r1 r2 : A,
      SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t w a d h (addA A (addA A c s2) (ofNatA A 1)) (zeroA A) k')
        (ZF171.VM.registers np t w a d h r1 r2 (zeroA A)) →
      SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t w a d h c s2 (addA A k' (addA A c (ofNatA A 1))))
        (ZF171.VM.registers np t w a d h r1 r2 (zeroA A)) := by
  intro c s2 k' r1 r2 hnext'
  have hP : Definable1 A (fun c => ∀ u : A,
      SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t w a d h (addA A (addA A c (cFstA A u)) (ofNatA A 1)) (zeroA A) (cSndA A u))
        (ZF171.VM.registers np t w a d h r1 r2 (zeroA A)) →
      SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t w a d h c (cFstA A u) (addA A (cSndA A u) (addA A c (ofNatA A 1))))
        (ZF171.VM.registers np t w a d h r1 r2 (zeroA A))) := by
    refine pa_definable1_all' hPA ?_
    let fc : A → A := cFstA A
    let fs2 : A → A := fun z => cFstA A (cSndA A z)
    let fk' : A → A := fun z => cSndA A (cSndA A z)
    have hfc : DefinableFun1 A fc := pa_definableFun1_cFst hPA
    have hfs2 : DefinableFun1 A fs2 :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfk' : DefinableFun1 A fk' :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have h1 : Definable1 A (fun z => SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t w a d h
          (addA A (addA A (fc z) (fs2 z)) (ofNatA A 1)) (zeroA A) (fk' z))
        (ZF171.VM.registers np t w a d h r1 r2 (zeroA A))) :=
      pa_definable1_subReachesRegsA hPA k₀ tgt
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
        (pa_definableFun1_add_f (pa_definableFun1_add_f hfc hfs2) (DefinableFun1.const
          (ofNatA A 1)))
        (DefinableFun1.const (zeroA A)) hfk'
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
        (DefinableFun1.const r1) (DefinableFun1.const r2) (DefinableFun1.const (zeroA A))
    have h2 : Definable1 A (fun z => SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t w a d h (fc z) (fs2 z)
          (addA A (fk' z) (addA A (fc z) (ofNatA A 1))))
        (ZF171.VM.registers np t w a d h r1 r2 (zeroA A))) :=
      pa_definable1_subReachesRegsA hPA k₀ tgt
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
        hfc hfs2 (pa_definableFun1_add_f hfk' (pa_definableFun1_add_f hfc (DefinableFun1.const
          (ofNatA A 1))))
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
        (DefinableFun1.const r1) (DefinableFun1.const r2) (DefinableFun1.const (zeroA A))
    exact h1.imp h2
  have hrun := (Definable1.induction hPA hP ?_ ?_) c (cPairA A s2 k')
  · have hnext'' : SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t w a d h (addA A (addA A c (cFstA A (cPairA A s2 k'))) (ofNatA A 1))
          (zeroA A) (cSndA A (cPairA A s2 k')))
        (ZF171.VM.registers np t w a d h r1 r2 (zeroA A)) := by
      simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA] using hnext'
    simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA] using hrun hnext''
  · intro u hu
    have h01 : addA A (cSndA A u) (addA A (zeroA A) (ofNatA A 1)) = succA A (cSndA A u) := by
      rw [pa_zero_add hPA, show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ,
        (basicLaws_of_model hPA).add_zero]
    have h02 : addA A (addA A (zeroA A) (cFstA A u)) (ofNatA A 1) = succA A (cFstA A u) := by
      rw [pa_zero_add hPA, show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ,
        (basicLaws_of_model hPA).add_zero]
    rw [h01]
    rw [h02] at hu
    have hdec8 :
      SubExecA A registerNode_31 (ZF171.VM.registers np t w a d h (zeroA A) (cFstA A u) (succA A (cSndA A u))) .norm
        (ZF171.VM.registers np t w a d h (zeroA A) (cFstA A u) (cSndA A u)) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .pending ⟨np, t, w, a, d, h, (zeroA A), (cFstA A u), (succA A (cSndA A u))⟩ (cSndA A u))]
      exact subExecA_decSucc hPA rfl
    have h23 := registerNode_22_step_zeroA hPA np t w a d h (cFstA A u) (cSndA A u)
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec8
      (ProgramTree.subtree_append_node registerDAG registerNode_31 registerNode_22 6 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_31 registerNode_22 6 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA h23
      (ProgramTree.subtree_append_node registerDAG registerNode_31 registerNode_22 6 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 hu)
  · intro m ih u hm_next
    have hk_eq : addA A (cSndA A u) (addA A (succA A m) (ofNatA A 1)) =
        succA A (addA A (cSndA A u) (addA A m (ofNatA A 1))) := by
      rw [pa_succ_add hPA, (basicLaws_of_model hPA).add_succ]
    have hsum_eq : addA A (addA A (succA A m) (cFstA A u)) (ofNatA A 1) =
        addA A (addA A m (succA A (cFstA A u))) (ofNatA A 1) := by
      rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]
    rw [hk_eq]
    rw [hsum_eq] at hm_next
    refine registerNode_42_step_succA hPA np t w a d h m (cFstA A u)
      (addA A (cSndA A u) (addA A m (ofNatA A 1))) r1 r2 hsub hloc htgt ?_
    have ih' := ih (cPairA A (succA A (cFstA A u)) (cSndA A u))
    simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at ih'
    exact ih' hm_next

private theorem registerNode_42_diagA (np t w a d h pl : A) :
    SubExecA A registerNode_42 (ZF171.VM.registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np t w a d h (fstC A pl) (sndC A pl) (zeroA A)) := by
  intro pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  let x := fstC A pl
  let y := sndC A pl
  have hpl_eq : pl = pairC A x y := (pa_pairC_unpairC hPA pl).symm
  have hxy : addA A (triA A (addA A x y)) y = pl := by
    rw [hpl_eq, pairC, cPairA, pa_add_comm hPA y x]
  have hP : Definable1 A (fun rem => ∀ d_loop : A,
      addA A d_loop rem = addA A x y →
      SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t w a d h d_loop (zeroA A)
          (addA A (subA A (triA A (addA A x y)) (triA A d_loop)) y))
        (ZF171.VM.registers np t w a d h x y (zeroA A))) := by
    refine pa_definable1_all' hPA ?_
    let fd : A → A := cSndA A
    let frem : A → A := cFstA A
    have hfd : DefinableFun1 A fd := pa_definableFun1_cSnd hPA
    have hfrem : DefinableFun1 A frem := pa_definableFun1_cFst hPA
    have heq : Definable1 A (fun u => addA A (fd u) (frem u) = addA A x y) :=
      Definable1.eq_const_right (pa_definableFun1_add_f hfd hfrem)
    have hpl_fun :
      DefinableFun1 A (fun u => addA A (subA A (triA A (addA A x y)) (triA A (fd u))) y) :=
      pa_definableFun1_add_f (pa_definableFun1_sub_f hPA (DefinableFun1.const _)
        (pa_definableFun1_tri_f hPA hfd)) (DefinableFun1.const y)
    have hr := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      hfd (DefinableFun1.const (zeroA A)) hpl_fun
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const x) (DefinableFun1.const y) (DefinableFun1.const (zeroA A))
    exact heq.imp hr
  have hmain := (Definable1.induction hPA hP ?_ ?_) (addA A x y) (zeroA A) (pa_zero_add hPA _)
  · simpa [pa_tri_zero hPA, pa_sub_zero hPA, hxy] using hmain
  · intro d_loop hd
    rw [(basicLaws_of_model hPA).add_zero] at hd
    rw [hd, pa_sub_eq_of_add_eq hPA ((basicLaws_of_model hPA).add_zero (triA A (addA A x y))), pa_zero_add hPA]
    have hle : leA A y (addA A x y) := ⟨x, by rw [pa_add_comm hPA]⟩
    have h43le := registerNode_42_leA hPA np t w a d h y (addA A x y) (zeroA A) hle
    have hsub_xy : subA A (addA A x y) y = x := pa_sub_eq_of_add_eq hPA (pa_add_comm hPA y x)
    rw [hsub_xy, pa_zero_add hPA] at h43le
    exact subReachesRegsA_of_subExecA hPA h43le hsub hloc htgt
  · intro m ih d_loop hd
    have hd_succ : addA A (succA A d_loop) m = addA A x y := by
      rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]; exact hd
    have hle_succ : leA A (succA A d_loop) (addA A x y) := ⟨m, hd_succ⟩
    have htri_le : leA A (triA A (succA A d_loop)) (triA A (addA A x y)) := pa_tri_mono hPA hle_succ
    let rem := subA A (triA A (addA A x y)) (triA A (succA A d_loop))
    have htri_sum : addA A (triA A (succA A d_loop)) rem = triA A (addA A x y) :=
      pa_add_sub_of_le htri_le
    have hsub_d : subA A (triA A (addA A x y)) (triA A d_loop) = addA A (succA A d_loop) rem := by
      apply pa_sub_eq_of_add_eq hPA
      rw [← htri_sum, pa_tri_succ hPA, pa_add_assoc hPA]
    have hk_eq : addA A (subA A (triA A (addA A x y)) (triA A d_loop)) y =
        addA A (addA A rem y) (addA A d_loop (ofNatA A 1)) := by
      have hsuc : succA A d_loop = addA A d_loop (ofNatA A 1) := by
        rw [show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]
      rw [hsub_d, hsuc, pa_add_assoc hPA,
        pa_add_comm hPA (addA A d_loop (ofNatA A 1)) (addA A rem y)]
    have hih : SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t w a d h (addA A (addA A d_loop (zeroA A)) (ofNatA A 1)) (zeroA A)
          (addA A rem y))
        (ZF171.VM.registers np t w a d h x y (zeroA A)) := by
      have hs1 : addA A (addA A d_loop (zeroA A)) (ofNatA A 1) = succA A d_loop := by
        rw [(basicLaws_of_model hPA).add_zero, show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ,
          (basicLaws_of_model hPA).add_zero]
      rw [hs1]
      exact ih (succA A d_loop) hd_succ
    rw [hk_eq]
    exact registerNode_42_step_diag_reachesA hPA np t w a d h hsub hloc htgt d_loop (zeroA A)
      (addA A rem y) x y hih

private theorem registerNode_44_runsA (np t w a d h s1 : A) :
    ∀ pl s2 : A, SubExecA A registerNode_44 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w a d h s1 (zeroA A) (addA A pl s2)) := by
  intro pl s2 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun s2 => ∀ pl : A, SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t w a d h s1 s2 pl)
      (ZF171.VM.registers np t w a d h s1 (zeroA A) (addA A pl s2))) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const s1) (pa_definableFun1_cFst hPA) (pa_definableFun1_cSnd hPA)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const s1) (DefinableFun1.const (zeroA A))
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA))
  refine (Definable1.induction hPA hP ?_ ?_) s2 pl
  · intro pl'
    rw [(basicLaws_of_model hPA).add_zero]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨7, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih pl'
    have hdec : SubExecA A registerNode_17 (ZF171.VM.registers np t w a d h s1 (succA A m) pl') .norm
        (ZF171.VM.registers np t w a d h s1 m pl') := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₂ ⟨np, t, w, a, d, h, s1, (succA A m), pl'⟩ m)]
      exact subExecA_decSucc hPA rfl
    have hinc : SubExecA A registerNode_43 (ZF171.VM.registers np t w a d h s1 m pl') (.cont 1)
        (ZF171.VM.registers np t w a d h s1 m (succA A pl')) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .pending ⟨np, t, w, a, d, h, s1, m, pl'⟩ (succA A pl'))]
      exact subExecA_incContinue hPA ⟨8, by decide⟩ 1 _
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec
      (ProgramTree.subtree_append_node registerDAG registerNode_17 registerNode_43 2 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_17 registerNode_43 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hinc
      (ProgramTree.subtree_append_node registerDAG registerNode_17 registerNode_43 2 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    have ih' := ih (succA A pl')
    rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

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
  intro a s1 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun s1 => ∀ a : A, SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t w a d h s1 s2 pl)
      (ZF171.VM.registers np t w (addA A a s1) d h (zeroA A) s2 pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (pa_definableFun1_cSnd hPA) (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_cFst hPA) (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA))
      (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const s2) (DefinableFun1.const pl)
  refine (Definable1.induction hPA hP ?_ ?_) s1 a
  · intro a'
    rw [(basicLaws_of_model hPA).add_zero]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨6, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih a'
    have hdec : SubExecA A registerNode_1 (ZF171.VM.registers np t w a' d h (succA A m) s2 pl) .norm
        (ZF171.VM.registers np t w a' d h m s2 pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨np, t, w, a', d, h, (succA A m), s2, pl⟩ m)]
      exact subExecA_decSucc hPA rfl
    have hinc : SubExecA A registerNode_46 (ZF171.VM.registers np t w a' d h m s2 pl) (.cont 1)
        (ZF171.VM.registers np t w (succA A a') d h m s2 pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .parameter ⟨np, t, w, a', d, h, m, s2, pl⟩ (succA A a'))]
      exact subExecA_incContinue hPA ⟨3, by decide⟩ 1 _
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec
      (ProgramTree.subtree_append_node registerDAG registerNode_1 registerNode_46 2 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_1 registerNode_46 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hinc
      (ProgramTree.subtree_append_node registerDAG registerNode_1 registerNode_46 2 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    have ih' := ih (succA A a')
    rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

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
  intro w s1 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun w => ∀ s1 : A, SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t w a d h s1 s2 pl)
      (ZF171.VM.registers np t (zeroA A) a d h (addA A s1 w) s2 pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (pa_definableFun1_cFst hPA)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_cSnd hPA) (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const (zeroA A))
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA))
      (DefinableFun1.const s2) (DefinableFun1.const pl)
  refine (Definable1.induction hPA hP ?_ ?_) w s1
  · intro s1'
    rw [(basicLaws_of_model hPA).add_zero]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨2, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih s1'
    have hdec : SubExecA A registerNode_14 (ZF171.VM.registers np t (succA A m) a d h s1' s2 pl) .norm
        (ZF171.VM.registers np t m a d h s1' s2 pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .stack ⟨np, t, (succA A m), a, d, h, s1', s2, pl⟩ m)]
      exact subExecA_decSucc hPA rfl
    have hinc : SubExecA A registerNode_18 (ZF171.VM.registers np t m a d h s1' s2 pl) (.cont 1)
        (ZF171.VM.registers np t m a d h (succA A s1') s2 pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨np, t, m, a, d, h, s1', s2, pl⟩ (succA A s1'))]
      exact subExecA_incContinue hPA ⟨6, by decide⟩ 1 _
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec
      (ProgramTree.subtree_append_node registerDAG registerNode_14 registerNode_18 2 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_14 registerNode_18 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hinc
      (ProgramTree.subtree_append_node registerDAG registerNode_14 registerNode_18 2 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    have ih' := ih (succA A s1')
    rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

theorem registerNode_54_runsA (np w a d h s2 pl : A) :
    ∀ t s1 : A, SubExecA A registerNode_54 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np (zeroA A) w a d h (addA A s1 t) s2 pl) := by
  intro t s1 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun t => ∀ s1 : A, SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t w a d h s1 s2 pl)
      (ZF171.VM.registers np (zeroA A) w a d h (addA A s1 t) s2 pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (pa_definableFun1_cFst hPA) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_cSnd hPA) (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const (zeroA A)) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA))
      (DefinableFun1.const s2) (DefinableFun1.const pl)
  refine (Definable1.induction hPA hP ?_ ?_) t s1
  · intro s1'
    rw [(basicLaws_of_model hPA).add_zero]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨1, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih s1'
    have hdec : SubExecA A registerNode_53 (ZF171.VM.registers np (succA A m) w a d h s1' s2 pl) .norm
        (ZF171.VM.registers np m w a d h s1' s2 pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨np, (succA A m), w, a, d, h, s1', s2, pl⟩ m)]
      exact subExecA_decSucc hPA rfl
    have hinc : SubExecA A registerNode_18 (ZF171.VM.registers np m w a d h s1' s2 pl) (.cont 1)
        (ZF171.VM.registers np m w a d h (succA A s1') s2 pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨np, m, w, a, d, h, s1', s2, pl⟩ (succA A s1'))]
      exact subExecA_incContinue hPA ⟨6, by decide⟩ 1 _
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec
      (ProgramTree.subtree_append_node registerDAG registerNode_53 registerNode_18 2 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_53 registerNode_18 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hinc
      (ProgramTree.subtree_append_node registerDAG registerNode_53 registerNode_18 2 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    have ih' := ih (succA A s1')
    rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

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

private theorem registerNode_57_step_diag_reachesA (np w ar d h pl m r_s2 : A)
    {pref : List Bool} {k₀ tgt : Fin registerDAG.size}
    (hsub : ProgramTree.subtree registerDAG pref = some registerNode_57)
    (hloc : registerDAG.locate pref 0 = some k₀.val)
    (_htgt : ProgramTree.exitTarget registerDAG pref .norm = some tgt) :
    ∀ c t_c k_c : A, addA A t_c c = succA A m →
      SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np (zeroA A) w ar d h m (succA A (addA A k_c c)) pl)
        (ZF171.VM.registers np (zeroA A) w ar d h (zeroA A) r_s2 pl) →
      SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t_c w ar d h c k_c pl)
        (ZF171.VM.registers np (zeroA A) w ar d h (zeroA A) r_s2 pl) := by
  intro c t_c k_c hsum hnext
  have hP : Definable1 A (fun c => ∀ t_c k_c : A, addA A t_c c = succA A m →
      SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np (zeroA A) w ar d h m (succA A (addA A k_c c)) pl)
        (ZF171.VM.registers np (zeroA A) w ar d h (zeroA A) r_s2 pl) →
      SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t_c w ar d h c k_c pl)
        (ZF171.VM.registers np (zeroA A) w ar d h (zeroA A) r_s2 pl)) := by
    refine pa_definable1_all2' hPA ?_
    let fc : A → A := cFstA A
    let ft : A → A := fun u => cFstA A (cSndA A u)
    let fk : A → A := fun u => cSndA A (cSndA A u)
    have hfc : DefinableFun1 A fc := pa_definableFun1_cFst hPA
    have hft : DefinableFun1 A ft := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfk : DefinableFun1 A fk := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have heq : Definable1 A (fun u => addA A (ft u) (fc u) = succA A m) :=
      Definable1.eq_const_right (pa_definableFun1_add_f hft hfc)
    have hr1 := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const (zeroA A)) (DefinableFun1.const w)
      (DefinableFun1.const ar) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const m) (DefinableFun1.succ.comp (pa_definableFun1_add_f hfk hfc))
      (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const (zeroA A)) (DefinableFun1.const w)
      (DefinableFun1.const ar) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const r_s2) (DefinableFun1.const pl)
    have hr2 := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) hft (DefinableFun1.const w)
      (DefinableFun1.const ar) (DefinableFun1.const d) (DefinableFun1.const h)
      hfc hfk (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const (zeroA A)) (DefinableFun1.const w)
      (DefinableFun1.const ar) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const r_s2) (DefinableFun1.const pl)
    exact heq.imp (hr1.imp hr2)
  refine (Definable1.induction hPA hP ?_ ?_) c t_c k_c hsum hnext
  · intro t' k' htc hnx
    rw [(basicLaws_of_model hPA).add_zero] at htc hnx
    have hinc1 : SubExecA A registerNode_52 (ZF171.VM.registers np t' w ar d h (zeroA A) k' pl) .norm
        (ZF171.VM.registers np (succA A t') w ar d h (zeroA A) k' pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨np, t', w, ar, d, h, (zeroA A), k', pl⟩ (succA A t'))]
      exact subExecA_inc hPA ⟨1, by decide⟩ _
    have h54 := registerNode_54_runsA hPA np w ar d h k' pl (succA A t') (zeroA A)
    rw [pa_zero_add hPA] at h54
    have h55 : SubExecA A registerNode_55 (ZF171.VM.registers np (succA A t') w ar d h (zeroA A) k' pl) .norm
        (ZF171.VM.registers np (zeroA A) w ar d h (succA A t') k' pl) :=
      subExecA_nodeSeqNorm hPA (registerNode_16_zeroA hPA np (succA A t') w ar d h k' pl) h54
    have hdec6 : SubExecA A registerNode_38 (ZF171.VM.registers np (zeroA A) w ar d h (succA A t') k' pl) (.cont 1)
        (ZF171.VM.registers np (zeroA A) w ar d h t' k' pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨np, (zeroA A), w, ar, d, h, (succA A t'), k', pl⟩ t')]
      exact subExecA_decCont1_succ hPA rfl
    have h56s : SubExecA A registerNode_56 (ZF171.VM.registers np (zeroA A) w ar d h t' k' pl) (.cont 1)
        (ZF171.VM.registers np (zeroA A) w ar d h m (succA A k') pl) := by
      rw [htc]
      exact registerNode_56_step_succA hPA np (zeroA A) w ar d h m k' pl
    have h56_full :
      SubExecA A registerNode_56 (ZF171.VM.registers np (succA A t') w ar d h (zeroA A) k' pl) (.cont 1)
        (ZF171.VM.registers np (zeroA A) w ar d h m (succA A k') pl) :=
      subExecA_nodeSeqContLoop hPA h55 hdec6 h56s
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hinc1
      (ProgramTree.subtree_append_node registerDAG registerNode_52 registerNode_56 6 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_52 registerNode_56 6 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA h56_full
      (ProgramTree.subtree_append_node registerDAG registerNode_52 registerNode_56 6 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 hnx)
  · intro c' ihc t' k' htc hnx
    have hinc1 : SubExecA A registerNode_52 (ZF171.VM.registers np t' w ar d h (succA A c') k' pl) .norm
        (ZF171.VM.registers np (succA A t') w ar d h (succA A c') k' pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨np, t', w, ar, d, h, (succA A c'), k', pl⟩ (succA A t'))]
      exact subExecA_inc hPA ⟨1, by decide⟩ _
    have h56s := registerNode_56_step_succA hPA np (succA A t') w ar d h c' k' pl
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hinc1
      (ProgramTree.subtree_append_node registerDAG registerNode_52 registerNode_56 6 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_52 registerNode_56 6 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA h56s
      (ProgramTree.subtree_append_node registerDAG registerNode_52 registerNode_56 6 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    have htc' : addA A (succA A t') c' = succA A m := by
      rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]; exact htc
    have hnx' : SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np (zeroA A) w ar d h m (succA A (addA A (succA A k') c')) pl)
        (ZF171.VM.registers np (zeroA A) w ar d h (zeroA A) r_s2 pl) := by
      rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]; exact hnx
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 (ihc (succA A t')
      (succA A k') htc' hnx'))

/-- `PAIR_CORE_5` (`registerNode_57`) inside `A ⊨ PA`: `(t, s1, k) → (0, 0, k + pairC A t s1)`. -/
private theorem registerNode_57_runsA (np w ar d h pl : A) :
    ∀ t s1 k : A, SubExecA A registerNode_57 (ZF171.VM.registers np t w ar d h s1 k pl) .norm
      (ZF171.VM.registers np (zeroA A) w ar d h (zeroA A) (addA A k (pairC A t s1)) pl) := by
  intro t s1 k pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun S => ∀ t0 s10 k0 : A, addA A t0 s10 = S →
      SubReachesRegsA A k₀ tgt
        (ZF171.VM.registers np t0 w ar d h s10 k0 pl)
        (ZF171.VM.registers np (zeroA A) w ar d h (zeroA A) (addA A k0 (pairC A t0 s10)) pl)) := by
    refine pa_definable1_all3' hPA ?_
    let fS : A → A := cFstA A
    let ft : A → A := fun u => cFstA A (cSndA A u)
    let fs1 : A → A := fun u => cFstA A (cSndA A (cSndA A u))
    let fk : A → A := fun u => cSndA A (cSndA A (cSndA A u))
    have hS : DefinableFun1 A fS := pa_definableFun1_cFst hPA
    have hft : DefinableFun1 A ft := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfs1 : DefinableFun1 A fs1 :=
      (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp
        (pa_definableFun1_cSnd hPA))
    have hfk : DefinableFun1 A fk :=
      (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp
        (pa_definableFun1_cSnd hPA))
    have heq : Definable1 A (fun u => addA A (ft u) (fs1 u) = fS u) :=
      Definable1.eq_funs (pa_definableFun1_add_f hft hfs1) hS
    have hpc : DefinableFun1 A (fun u => pairC A (ft u) (fs1 u)) :=
      DefinableFun1.app2 (pa_definableFun2_pairC hPA) hft hfs1
    have hr := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) hft (DefinableFun1.const w) (DefinableFun1.const ar)
      (DefinableFun1.const d) (DefinableFun1.const h) hfs1 hfk (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const (zeroA A)) (DefinableFun1.const w)
      (DefinableFun1.const ar) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const (zeroA A)) (pa_definableFun1_add_f hfk hpc) (DefinableFun1.const pl)
    exact heq.imp hr
  refine (Definable1.induction hPA hP ?_ ?_) (addA A t s1) t s1 k rfl
  · intro t0 s10 k0 h0
    rcases (pa_add_eq_zero_iff hPA).mp h0 with ⟨rfl, rfl⟩
    have hinc1 : SubExecA A registerNode_52 (ZF171.VM.registers np (zeroA A) w ar d h (zeroA A) k0 pl) .norm
        (ZF171.VM.registers np (ofNatA A 1) w ar d h (zeroA A) k0 pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨np, (zeroA A), w, ar, d, h, (zeroA A), k0, pl⟩ (ofNatA A 1))]
      exact subExecA_inc hPA ⟨1, by decide⟩ _
    have h54 := registerNode_54_runsA hPA np w ar d h k0 pl (ofNatA A 1) (zeroA A)
    rw [pa_zero_add hPA] at h54
    have h55 : SubExecA A registerNode_55 (ZF171.VM.registers np (ofNatA A 1) w ar d h (zeroA A) k0 pl) .norm
        (ZF171.VM.registers np (zeroA A) w ar d h (ofNatA A 1) k0 pl) :=
      subExecA_nodeSeqNorm hPA (registerNode_16_zeroA hPA np (ofNatA A 1) w ar d h k0 pl) h54
    have hdec6 : SubExecA A registerNode_38 (ZF171.VM.registers np (zeroA A) w ar d h (ofNatA A 1) k0 pl) (.cont 1)
        (ZF171.VM.registers np (zeroA A) w ar d h (zeroA A) k0 pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨np, (zeroA A), w, ar, d, h, (ofNatA A 1), k0, pl⟩ (zeroA A))]
      exact subExecA_decCont1_succ hPA rfl
    have hcp0 : pairC A (zeroA A) (zeroA A) = zeroA A := by
      change cPairA A (zeroA A) (zeroA A) = zeroA A
      simp [cPairA, (basicLaws_of_model hPA).add_zero, pa_tri_zero hPA]
    rw [hcp0, (basicLaws_of_model hPA).add_zero]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeSeqContBrk1 hPA hinc1
        (subExecA_nodeSeqContLoop hPA h55 hdec6 (registerNode_56_zero_zeroA hPA np w ar d h k0 pl)))
      hsub hloc htgt
  · intro m ih t0 s10 k0 hsum
    have ih' := ih (zeroA A) m (succA A (addA A k0 s10)) (pa_zero_add hPA m)
    have hcp_eq : addA A (succA A (addA A k0 s10)) (pairC A (zeroA A) m) =
        addA A k0 (pairC A t0 s10) := by
      change addA A (succA A (addA A k0 s10)) (addA A (triA A (addA A m (zeroA A))) m) =
        addA A k0 (addA A (triA A (addA A s10 t0)) s10)
      rw [(basicLaws_of_model hPA).add_zero, pa_add_comm hPA s10 t0, hsum, pa_tri_succ hPA]
      calc addA A (succA A (addA A k0 s10)) (addA A (triA A m) m)
          = succA A (addA A (addA A k0 s10) (addA A (triA A m) m)) := pa_succ_add hPA _ _
        _ = addA A (addA A k0 s10) (succA A (addA A (triA A m) m)) := ((basicLaws_of_model hPA).add_succ _ _).symm
        _ = addA A (addA A k0 s10) (addA A (triA A m) (succA A m)) := by rw [← (basicLaws_of_model hPA).add_succ]
        _ = addA A k0 (addA A s10 (addA A (triA A m) (succA A m))) := pa_add_assoc hPA _ _ _
        _ = addA A k0 (addA A (addA A (triA A m) (succA A m)) s10) := by
            rw [pa_add_comm hPA s10 _]
    rw [hcp_eq] at ih'
    exact registerNode_57_step_diag_reachesA hPA np w ar d h pl m (addA A k0 (pairC A t0 s10))
      hsub hloc htgt s10 t0 k0 hsum ih'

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
  intro t h s1 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun h => ∀ t s1 : A, SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t w a d h s1 (zeroA A) pl)
      (ZF171.VM.registers np (addA A t h) w a d (zeroA A) (addA A s1 h) (zeroA A) pl)) := by
    refine pa_definable1_all2' hPA ?_
    have hm : DefinableFun1 A (fun u => cFstA A u) := pa_definableFun1_cFst hPA
    have ht : DefinableFun1 A (fun u => cFstA A (cSndA A u)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hs1 : DefinableFun1 A (fun u => cSndA A (cSndA A u)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) ht (DefinableFun1.const w) (DefinableFun1.const a)
      (DefinableFun1.const d) hm hs1 (DefinableFun1.const (zeroA A)) (DefinableFun1.const pl)
      (DefinableFun1.const np) (pa_definableFun1_add_f ht hm) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const (zeroA A))
      (pa_definableFun1_add_f hs1 hm) (DefinableFun1.const (zeroA A)) (DefinableFun1.const pl)
  refine (Definable1.induction hPA hP ?_ ?_) h t s1
  · intro t' s1'
    rw [(basicLaws_of_model hPA).add_zero, (basicLaws_of_model hPA).add_zero]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨5, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih t' s1'
    have hdec : SubExecA A registerNode_0 (ZF171.VM.registers np t' w a d (succA A m) s1' (zeroA A) pl) .norm
        (ZF171.VM.registers np t' w a d m s1' (zeroA A) pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .hypothesis ⟨np, t', w, a, d, (succA A m), s1', (zeroA A), pl⟩ m)]
      exact subExecA_decSucc hPA rfl
    have hinc1 : SubExecA A registerNode_52 (ZF171.VM.registers np t' w a d m s1' (zeroA A) pl) .norm
        (ZF171.VM.registers np (succA A t') w a d m s1' (zeroA A) pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨np, t', w, a, d, m, s1', (zeroA A), pl⟩ (succA A t'))]
      exact subExecA_inc hPA ⟨1, by decide⟩ _
    have hinc6 : SubExecA A registerNode_21 (ZF171.VM.registers np (succA A t') w a d m s1' (zeroA A) pl) (.cont 2)
        (ZF171.VM.registers np (succA A t') w a d m (succA A s1') (zeroA A) pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨np, (succA A t'), w, a, d, m, s1', (zeroA A), pl⟩ (succA A s1'))]
      exact subExecA_incContinue hPA ⟨6, by decide⟩ 2 _
    have h67 : SubExecA A registerNode_60 (ZF171.VM.registers np t' w a d m s1' (zeroA A) pl) (.cont 1)
        (ZF171.VM.registers np (succA A t') w a d m (succA A s1') (zeroA A) pl) :=
      subExecA_nodeSeqContEsc hPA hinc1 hinc6
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec
      (ProgramTree.subtree_append_node registerDAG registerNode_0 registerNode_60 3 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_0 registerNode_60 3 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA h67
      (ProgramTree.subtree_append_node registerDAG registerNode_0 registerNode_60 3 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    have ih' := ih (succA A t') (succA A s1')
    rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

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
  intro t d s1 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun d => ∀ t s1 : A, SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t w a d h s1 (zeroA A) pl)
      (ZF171.VM.registers np (addA A t d) w a (zeroA A) h (addA A s1 d) (zeroA A) pl)) := by
    refine pa_definable1_all2' hPA ?_
    have hm : DefinableFun1 A (fun u => cFstA A u) := pa_definableFun1_cFst hPA
    have ht : DefinableFun1 A (fun u => cFstA A (cSndA A u)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hs1 : DefinableFun1 A (fun u => cSndA A (cSndA A u)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) ht (DefinableFun1.const w) (DefinableFun1.const a)
      hm (DefinableFun1.const h) hs1 (DefinableFun1.const (zeroA A)) (DefinableFun1.const pl)
      (DefinableFun1.const np) (pa_definableFun1_add_f ht hm) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const (zeroA A)) (DefinableFun1.const h)
      (pa_definableFun1_add_f hs1 hm) (DefinableFun1.const (zeroA A)) (DefinableFun1.const pl)
  refine (Definable1.induction hPA hP ?_ ?_) d t s1
  · intro t' s1'
    rw [(basicLaws_of_model hPA).add_zero, (basicLaws_of_model hPA).add_zero]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨4, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih t' s1'
    have hdec : SubExecA A registerNode_64 (ZF171.VM.registers np t' w a (succA A m) h s1' (zeroA A) pl) .norm
        (ZF171.VM.registers np t' w a m h s1' (zeroA A) pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .depth ⟨np, t', w, a, (succA A m), h, s1', (zeroA A), pl⟩ m)]
      exact subExecA_decSucc hPA rfl
    have hinc1 : SubExecA A registerNode_52 (ZF171.VM.registers np t' w a m h s1' (zeroA A) pl) .norm
        (ZF171.VM.registers np (succA A t') w a m h s1' (zeroA A) pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨np, t', w, a, m, h, s1', (zeroA A), pl⟩ (succA A t'))]
      exact subExecA_inc hPA ⟨1, by decide⟩ _
    have hinc6 : SubExecA A registerNode_21 (ZF171.VM.registers np (succA A t') w a m h s1' (zeroA A) pl) (.cont 2)
        (ZF171.VM.registers np (succA A t') w a m h (succA A s1') (zeroA A) pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨np, (succA A t'), w, a, m, h, s1', (zeroA A), pl⟩ (succA A s1'))]
      exact subExecA_incContinue hPA ⟨6, by decide⟩ 2 _
    have h67 : SubExecA A registerNode_60 (ZF171.VM.registers np t' w a m h s1' (zeroA A) pl) (.cont 1)
        (ZF171.VM.registers np (succA A t') w a m h (succA A s1') (zeroA A) pl) :=
      subExecA_nodeSeqContEsc hPA hinc1 hinc6
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec
      (ProgramTree.subtree_append_node registerDAG registerNode_64 registerNode_60 3 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_64 registerNode_60 3 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA h67
      (ProgramTree.subtree_append_node registerDAG registerNode_64 registerNode_60 3 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    have ih' := ih (succA A t') (succA A s1')
    rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

private theorem registerNode_67_runsA (np t w a h s2 pl : A) :
    ∀ d s1 : A, SubExecA A registerNode_67 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w a (addA A d s1) h (zeroA A) s2 pl) := by
  intro d s1 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun s1 => ∀ d : A, SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t w a d h s1 s2 pl)
      (ZF171.VM.registers np t w a (addA A d s1) h (zeroA A) s2 pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (pa_definableFun1_cSnd hPA) (DefinableFun1.const h)
      (pa_definableFun1_cFst hPA) (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a)
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA))
      (DefinableFun1.const h) (DefinableFun1.const (zeroA A)) (DefinableFun1.const s2)
      (DefinableFun1.const pl)
  refine (Definable1.induction hPA hP ?_ ?_) s1 d
  · intro d'
    rw [(basicLaws_of_model hPA).add_zero]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨6, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih d'
    have hdec : SubExecA A registerNode_1 (ZF171.VM.registers np t w a d' h (succA A m) s2 pl) .norm
        (ZF171.VM.registers np t w a d' h m s2 pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨np, t, w, a, d', h, (succA A m), s2, pl⟩ m)]
      exact subExecA_decSucc hPA rfl
    have hinc : SubExecA A registerNode_66 (ZF171.VM.registers np t w a d' h m s2 pl) (.cont 1)
        (ZF171.VM.registers np t w a (succA A d') h m s2 pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .depth ⟨np, t, w, a, d', h, m, s2, pl⟩ (succA A d'))]
      exact subExecA_incContinue hPA ⟨4, by decide⟩ 1 _
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec
      (ProgramTree.subtree_append_node registerDAG registerNode_1 registerNode_66 2 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_1 registerNode_66 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hinc
      (ProgramTree.subtree_append_node registerDAG registerNode_1 registerNode_66 2 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    have ih' := ih (succA A d')
    rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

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
  intro t a s1 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun a => ∀ t s1 : A, SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t w a d h s1 (zeroA A) pl)
      (ZF171.VM.registers np (addA A t a) w (zeroA A) d h (addA A s1 a) (zeroA A) pl)) := by
    refine pa_definable1_all2' hPA ?_
    have hm : DefinableFun1 A (fun u => cFstA A u) := pa_definableFun1_cFst hPA
    have ht : DefinableFun1 A (fun u => cFstA A (cSndA A u)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hs1 : DefinableFun1 A (fun u => cSndA A (cSndA A u)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) ht (DefinableFun1.const w) hm
      (DefinableFun1.const d) (DefinableFun1.const h) hs1 (DefinableFun1.const (zeroA A))
      (DefinableFun1.const pl)
      (DefinableFun1.const np) (pa_definableFun1_add_f ht hm) (DefinableFun1.const w)
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_add_f hs1 hm) (DefinableFun1.const (zeroA A)) (DefinableFun1.const pl)
  refine (Definable1.induction hPA hP ?_ ?_) a t s1
  · intro t' s1'
    rw [(basicLaws_of_model hPA).add_zero, (basicLaws_of_model hPA).add_zero]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨3, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih t' s1'
    have hdec : SubExecA A registerNode_50 (ZF171.VM.registers np t' w (succA A m) d h s1' (zeroA A) pl) .norm
        (ZF171.VM.registers np t' w m d h s1' (zeroA A) pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .parameter ⟨np, t', w, (succA A m), d, h, s1', (zeroA A), pl⟩ m)]
      exact subExecA_decSucc hPA rfl
    have hinc1 : SubExecA A registerNode_52 (ZF171.VM.registers np t' w m d h s1' (zeroA A) pl) .norm
        (ZF171.VM.registers np (succA A t') w m d h s1' (zeroA A) pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨np, t', w, m, d, h, s1', (zeroA A), pl⟩ (succA A t'))]
      exact subExecA_inc hPA ⟨1, by decide⟩ _
    have hinc6 : SubExecA A registerNode_21 (ZF171.VM.registers np (succA A t') w m d h s1' (zeroA A) pl) (.cont 2)
        (ZF171.VM.registers np (succA A t') w m d h (succA A s1') (zeroA A) pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨np, (succA A t'), w, m, d, h, s1', (zeroA A), pl⟩ (succA A s1'))]
      exact subExecA_incContinue hPA ⟨6, by decide⟩ 2 _
    have h67 : SubExecA A registerNode_60 (ZF171.VM.registers np t' w m d h s1' (zeroA A) pl) (.cont 1)
        (ZF171.VM.registers np (succA A t') w m d h (succA A s1') (zeroA A) pl) :=
      subExecA_nodeSeqContEsc hPA hinc1 hinc6
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec
      (ProgramTree.subtree_append_node registerDAG registerNode_50 registerNode_60 3 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_50 registerNode_60 3 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA h67
      (ProgramTree.subtree_append_node registerDAG registerNode_50 registerNode_60 3 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    have ih' := ih (succA A t') (succA A s1')
    rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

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
  intro a s1 s2 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun a => ∀ s1 s2 : A, SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t w a d h s1 s2 pl)
      (ZF171.VM.registers np t w (zeroA A) d h (addA A s1 a) (addA A s2 a) pl)) := by
    refine pa_definable1_all2' hPA ?_
    have hm : DefinableFun1 A (fun u => cFstA A u) := pa_definableFun1_cFst hPA
    have hs1 : DefinableFun1 A (fun u => cFstA A (cSndA A u)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hs2 : DefinableFun1 A (fun u => cSndA A (cSndA A u)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w) hm
      (DefinableFun1.const d) (DefinableFun1.const h) hs1 hs2 (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_add_f hs1 hm) (pa_definableFun1_add_f hs2 hm) (DefinableFun1.const pl)
  refine (Definable1.induction hPA hP ?_ ?_) a s1 s2
  · intro s1' s2'
    rw [(basicLaws_of_model hPA).add_zero, (basicLaws_of_model hPA).add_zero]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨3, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih s1' s2'
    have hdec : SubExecA A registerNode_50 (ZF171.VM.registers np t w (succA A m) d h s1' s2' pl) .norm
        (ZF171.VM.registers np t w m d h s1' s2' pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .parameter ⟨np, t, w, (succA A m), d, h, s1', s2', pl⟩ m)]
      exact subExecA_decSucc hPA rfl
    have hinc7 : SubExecA A registerNode_139 (ZF171.VM.registers np t w m d h s1' s2' pl) .norm
        (ZF171.VM.registers np t w m d h s1' (succA A s2') pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₂ ⟨np, t, w, m, d, h, s1', s2', pl⟩ (succA A s2'))]
      exact subExecA_inc hPA ⟨7, by decide⟩ _
    have hinc6 : SubExecA A registerNode_21 (ZF171.VM.registers np t w m d h s1' (succA A s2') pl) (.cont 2)
        (ZF171.VM.registers np t w m d h (succA A s1') (succA A s2') pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨np, t, w, m, d, h, s1', (succA A s2'), pl⟩ (succA A s1'))]
      exact subExecA_incContinue hPA ⟨6, by decide⟩ 2 _
    have h56 : SubExecA A registerNode_140 (ZF171.VM.registers np t w m d h s1' s2' pl) (.cont 1)
        (ZF171.VM.registers np t w m d h (succA A s1') (succA A s2') pl) :=
      subExecA_nodeSeqContEsc hPA hinc7 hinc6
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec
      (ProgramTree.subtree_append_node registerDAG registerNode_50 registerNode_140 3 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_50 registerNode_140 3 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA h56
      (ProgramTree.subtree_append_node registerDAG registerNode_50 registerNode_140 3 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    have ih' := ih (succA A s1') (succA A s2')
    rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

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
  intro h d pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun d => ∀ h : A, SubReachesRegsA A k₀ tgt
      (ZF171.VM.registers np t w a d h s1 s2 pl)
      (ZF171.VM.registers np t w a (zeroA A) (addA A h d) s1 s2 pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (pa_definableFun1_cFst hPA) (pa_definableFun1_cSnd hPA)
      (DefinableFun1.const s1) (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const (zeroA A))
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA))
      (DefinableFun1.const s1) (DefinableFun1.const s2) (DefinableFun1.const pl)
  refine (Definable1.induction hPA hP ?_ ?_) d h
  · intro h'
    rw [(basicLaws_of_model hPA).add_zero]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (subExecA_decZero hPA ⟨4, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih h'
    have hdec : SubExecA A registerNode_64 (ZF171.VM.registers np t w a (succA A m) h' s1 s2 pl) .norm
        (ZF171.VM.registers np t w a m h' s1 s2 pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .depth ⟨np, t, w, a, (succA A m), h', s1, s2, pl⟩ m)]
      exact subExecA_decSucc hPA rfl
    have hinc : SubExecA A registerNode_27 (ZF171.VM.registers np t w a m h' s1 s2 pl) (.cont 1)
        (ZF171.VM.registers np t w a m (succA A h') s1 s2 pl) := by
      dsimp only [ZF171.VM.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .hypothesis ⟨np, t, w, a, m, h', s1, s2, pl⟩ (succA A h'))]
      exact subExecA_incContinue hPA ⟨5, by decide⟩ 1 _
    rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
      ⟨rPC, hrLoc, _, hrTgt⟩
    have h1 := subReachesRegsA_of_subExecA hPA hdec
      (ProgramTree.subtree_append_node registerDAG registerNode_64 registerNode_27 2 pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG registerNode_64 registerNode_27 2 pref 0 k₀.val hsub hloc).1 hrTgt
    have h2 := subReachesRegsA_of_subExecA hPA hinc
      (ProgramTree.subtree_append_node registerDAG registerNode_64 registerNode_27 2 pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc)
    have ih' := ih (succA A h')
    rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ] at ih'
    exact subReachesRegsA_trans hPA h1 (subReachesRegsA_trans hPA h2 ih')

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
