/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZF171.VM.TreeResolution
public import OpenTuring.RegisterMachine.Tree.Execution
public import ZF171.VM.RegisterPlacement
public import ZF171.Enumeration.AxiomTokens
public import OpenTuring.Calculus.CGB2.AxiomProgram.Nat
public import OpenTuring.Machine.Simulation
public import OpenTuring.Calculus.CGB2.BeforeAX.Execution
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.Group.Defs

/-!
# Register-machine simulation of the ZF171 proof enumerator

Adapted from the Apache-2.0 Cryptids ZF173 constructive simulation. The fresh
stage writes the current index to the second scratch register. The decoder
therefore executes SHIFT with that index as its unconsumed tail.
-/

open OpenTuring.Encoding.Pairing

@[expose] public section

namespace ZF171.Enumeration

open ZF171.VM.TreeData

open OpenTuring.RegisterMachine (ProgramTree DAGPrim)
open OpenTuring
open OpenTuring.Calculus.CGB2
open OpenTuring.Calculus.CGB2.BeforeAX (enumStep_decode_nonAx enumStep_decode_ax)

attribute [-simp] Nat.add_eq_left Nat.left_eq_add Nat.add_eq_right Nat.right_eq_add

/-! ## Register helpers and positive reachability -/

private def RMReachesPos (s₁ s₂ : RegisterMachine.State (Fin registerCount) (Fin registerDAG.size)) : Prop :=
  ∃ k : ℕ, 0 < k ∧ OpenTuring.PartialRun.advance (OpenTuring.RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt))) s₁ k = some s₂

private theorem rmReachesPos_step {s₁ s₂ : RegisterMachine.State (Fin registerCount) (Fin registerDAG.size)}
    (h : RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt)) s₁ = some s₂) : RMReachesPos s₁ s₂ :=
  ⟨1, Nat.zero_lt_one, by rw [PartialRun.advance_succ_left, h]; rfl⟩

private theorem rmReachesPos_trans {s₁ s₂ s₃ : RegisterMachine.State (Fin registerCount) (Fin registerDAG.size)}
    (h1 : RMReachesPos s₁ s₂) (h2 : RMReachesPos s₂ s₃) : RMReachesPos s₁ s₃ := by
  rcases h1 with ⟨k₁, hk₁, hr1⟩
  rcases h2 with ⟨k₂, hk₂, hr2⟩
  exact ⟨k₁ + k₂, by omega, PartialRun.advance_join hr1 hr2⟩

private theorem rmHalts_of_reachesPos {s₁ s₂ : RegisterMachine.State (Fin registerCount) (Fin registerDAG.size)}
    (h1 : RMReachesPos s₁ s₂) (h2 : OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt))) s₂) :
    OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt))) s₁ := by
  rcases h1 with ⟨k, _, hr⟩
  obtain ⟨m, finish, ran, stop⟩ := h2
  exact ⟨k + m, finish, PartialRun.advance_join hr ran, stop⟩

/-! ## 2. Constructive execution of the register tree -/

private def SubExecNat (u : ProgramTree registerCount) (regs₀ : Fin registerCount → ℕ)
    (ex : ProgramTree.Exit) (regs₁ : Fin registerCount → ℕ) : Prop :=
  ∀ (pref : List Bool) (k₀ : Fin registerDAG.size),
    ProgramTree.subtree registerDAG pref = some u →
    registerDAG.locate pref 0 = some k₀.val →
    match ex with
    | .halt => OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt))) ⟨k₀, regs₀⟩
    | _ => ∀ tgt : Fin registerDAG.size,
        ProgramTree.exitTarget registerDAG pref ex = some tgt →
        RMReachesPos ⟨k₀, regs₀⟩ ⟨tgt, regs₁⟩

private theorem subExecNat_inc (r : Fin registerCount) (regs : Fin registerCount → ℕ) :
    SubExecNat (.leaf (.inc r)) regs .norm (OpenTuring.Store.set regs r (regs r + 1)) := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : registerDAG.programWithFallback id (fun _ => .halt) k₀ = .inc r tgt :=
    ProgramTree.program_inc_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub htgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, hprog])

private theorem subExecNat_decZero (r : Fin registerCount) {regs : Fin registerCount → ℕ}
    (hz : regs r = 0) : SubExecNat (.leaf (.dec r)) regs (.brk 1) regs := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    ProgramTree.program_dec_of_leaf (mapReg := id) (fallback := fun _ => .halt)
      registerDAG_wellFormed hloc registerDAG_depths hsub
  have destination := Option.some.inj (atZero.symm.trans htgt)
  subst tgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, instruction, hz])

private theorem subExecNat_decSucc {r : Fin registerCount} {regs : Fin registerCount → ℕ} {v : ℕ}
    (hsucc : regs r = v + 1) : SubExecNat (.leaf (.dec r)) regs .norm (OpenTuring.Store.set regs r v) := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    ProgramTree.program_dec_of_leaf (mapReg := id) (fallback := fun _ => .halt)
      registerDAG_wellFormed hloc registerDAG_depths hsub
  have destination := Option.some.inj (atPositive.symm.trans htgt)
  subst tgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, instruction, hsucc])

private theorem subExecNat_clrDec (r : Fin registerCount) (regs : Fin registerCount → ℕ) :
    SubExecNat (.leaf (.clrDec r)) regs .norm (OpenTuring.Store.set regs r 0) := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : registerDAG.programWithFallback id (fun _ => .halt) k₀ = .decNZ r tgt k₀ :=
    ProgramTree.program_clrDec_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub htgt
  have hloop : ∀ v : ℕ, ∀ rs : Fin registerCount → ℕ, rs r = v →
      RMReachesPos ⟨k₀, rs⟩ ⟨tgt, OpenTuring.Store.set rs r 0⟩ := by
    intro v
    induction v with
    | zero =>
      intro rs hrz
      have hupd : OpenTuring.Store.set rs r 0 = rs := hrz ▸ OpenTuring.Store.set_same rs r
      rw [hupd]
      exact rmReachesPos_step (by simp [RegisterMachine.step, hprog, hrz])
    | succ m ih =>
      intro rs hrsucc
      have h1 : RMReachesPos ⟨k₀, rs⟩ ⟨k₀, OpenTuring.Store.set rs r m⟩ :=
        rmReachesPos_step (by simp [RegisterMachine.step, hprog, hrsucc])
      have h2 := ih (OpenTuring.Store.set rs r m) (by simp [OpenTuring.Store.set])
      rw [OpenTuring.Store.set_set] at h2
      exact rmReachesPos_trans h1 h2
  exact hloop (regs r) regs rfl

private theorem subExecNat_breakTo (d : ℕ) (regs : Fin registerCount → ℕ) :
    SubExecNat (.leaf (.breakTo d)) regs (.brk d) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : registerDAG.programWithFallback id (fun _ => .halt) k₀ = .jmp tgt :=
    ProgramTree.program_breakTo_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub htgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, hprog])

private theorem subExecNat_continueTo (d : ℕ) (regs : Fin registerCount → ℕ) :
    SubExecNat (.leaf (.continueTo d)) regs (.cont d) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : registerDAG.programWithFallback id (fun _ => .halt) k₀ = .jmp tgt :=
    ProgramTree.program_continueTo_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub htgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, hprog])

private theorem subExecNat_incContinue (r : Fin registerCount) (d : ℕ) (regs : Fin registerCount →
    ℕ) :
    SubExecNat (.leaf (.incContinue r d)) regs (.cont d) (OpenTuring.Store.set regs r (regs r + 1)) := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : registerDAG.programWithFallback id (fun _ => .halt) k₀ = .inc r tgt :=
    ProgramTree.program_incContinue_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub htgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, hprog])

private theorem subExecNat_halt (regs : Fin registerCount → ℕ) :
    SubExecNat (.leaf .halt) regs .halt regs := by
  intro pref k₀ hsub hloc
  have hprog : registerDAG.programWithFallback id (fun _ => .halt) k₀ = .halt :=
    ProgramTree.program_halt_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub
  exact ⟨0, _, rfl, by simp [RegisterMachine.step, hprog]⟩

private theorem subExecNat_inc_eq {r : Fin registerCount} {regs regs₁ : Fin registerCount → ℕ}
    (hupd : OpenTuring.Store.set regs r (regs r + 1) = regs₁) :
    SubExecNat (.leaf (.inc r)) regs .norm regs₁ :=
  hupd ▸ subExecNat_inc r regs

private theorem subExecNat_decSucc_eq {r : Fin registerCount} {regs regs₁ : Fin registerCount →
    ℕ} {v : ℕ}
    (hsucc : regs r = v + 1) (hupd : OpenTuring.Store.set regs r v = regs₁) :
    SubExecNat (.leaf (.dec r)) regs .norm regs₁ :=
  hupd ▸ subExecNat_decSucc hsucc

private theorem subExecNat_incContinue_eq {r : Fin registerCount} {d : ℕ}
    {regs regs₁ : Fin registerCount → ℕ}
    (hupd : OpenTuring.Store.set regs r (regs r + 1) = regs₁) :
    SubExecNat (.leaf (.incContinue r d)) regs (.cont d) regs₁ :=
  hupd ▸ subExecNat_incContinue r d regs

private theorem subExecNat_clrDec_eq {r : Fin registerCount} {regs regs₁ : Fin registerCount → ℕ}
    (hupd : OpenTuring.Store.set regs r 0 = regs₁) :
    SubExecNat (.leaf (.clrDec r)) regs .norm regs₁ :=
  hupd ▸ subExecNat_clrDec r regs

private abbrev natSubtreeReach (a : Fin registerDAG.size) (x : Fin registerCount → Nat)
    (b : Fin registerDAG.size) (y : Fin registerCount → Nat) : Prop :=
  RMReachesPos ⟨a, x⟩ ⟨b, y⟩

private abbrev natSubtreeHalt (pc : Fin registerDAG.size) (regs : Fin registerCount → Nat) : Prop :=
  OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt))) ⟨pc, regs⟩

private theorem subExecNat_nodeLeftHalt {n : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ : Fin registerCount → ℕ} (hl : SubExecNat l regs₀ .halt regs₁) :
    SubExecNat (.node n l r) regs₀ .halt regs₁ :=
  ProgramTree.SubtreeExecution.nodeLeftHalt (root := registerDAG) (regs₁ := regs₁)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    hl

private theorem subExecNat_nodeLeftBrk1 {n : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ : Fin registerCount → ℕ} (hl : SubExecNat l regs₀ (.brk 1) regs₁) :
    SubExecNat (.node n l r) regs₀ .norm regs₁ :=
  ProgramTree.SubtreeExecution.nodeLeftBrk1 (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    hl

private theorem subExecNat_nodeLeftCont {n d : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ : Fin registerCount → ℕ} (hd : 0 < d)
    (hl : SubExecNat l regs₀ (.cont d) regs₁) :
    SubExecNat (.node n l r) regs₀ (.cont d) regs₁ :=
  ProgramTree.SubtreeExecution.nodeLeftCont (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    hd hl

private theorem subExecNat_nodeSeqHalt {n : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ .halt regs₂) :
    SubExecNat (.node n l r) regs₀ .halt regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqHalt (root := registerDAG) (regs₂ := regs₂)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmHalts_of_reachesPos h1 h2) hl hr

private theorem subExecNat_nodeSeqNorm {n : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ .norm regs₂) :
    SubExecNat (.node n l r) regs₀ .norm regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqNorm (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmReachesPos_trans h1 h2) hl hr

private theorem subExecNat_nodeSeqBrk {n d : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ} (hd : 0 < d)
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.brk d) regs₂) :
    SubExecNat (.node n l r) regs₀ (.brk d) regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqBrk (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmReachesPos_trans h1 h2) hd hl hr

private theorem subExecNat_nodeSeqContEsc {n d : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.cont (d + 2)) regs₂) :
    SubExecNat (.node n l r) regs₀ (.cont (d + 1)) regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqContEsc (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmReachesPos_trans h1 h2) hl hr

private theorem subExecNat_nodeSeqContLoop {n : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ regs₃ : Fin registerCount → ℕ} {ex : ProgramTree.Exit}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.cont 1) regs₂)
    (ih : SubExecNat (.node n l r) regs₂ ex regs₃) :
    SubExecNat (.node n l r) regs₀ ex regs₃ :=
  ProgramTree.SubtreeExecution.nodeSeqContLoop (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmReachesPos_trans h1 h2) (fun h1 h2 => rmHalts_of_reachesPos h1 h2) hl hr ih


private theorem subExecNat_decCont1_zero (r : Fin registerCount) {regs : Fin registerCount → ℕ}
    (hz : regs r = 0) : SubExecNat (.leaf (.decCont1 r)) regs (.contBrk 2) regs := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    ProgramTree.program_decCont1_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub (registerDAG_instruction id k₀)
  have destination := Option.some.inj (atZero.symm.trans htgt)
  subst tgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, instruction, hz])

private theorem subExecNat_decCont1_succ {r : Fin registerCount} {regs : Fin registerCount →
    ℕ} {v : ℕ}
    (hsucc : regs r = v + 1) :
      SubExecNat (.leaf (.decCont1 r)) regs (.cont 1) (OpenTuring.Store.set regs r v) := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    ProgramTree.program_decCont1_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub (registerDAG_instruction id k₀)
  have destination := Option.some.inj (atPositive.symm.trans htgt)
  subst tgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, instruction, hsucc])

private theorem subExecNat_decCont1_succ_eq {r : Fin registerCount}
    {regs regs₁ : Fin registerCount → ℕ} {v : ℕ}
    (hsucc : regs r = v + 1) (hupd : OpenTuring.Store.set regs r v = regs₁) :
    SubExecNat (.leaf (.decCont1 r)) regs (.cont 1) regs₁ :=
  hupd ▸ subExecNat_decCont1_succ hsucc

private theorem subExecNat_nodeSeqContBrk1 {n : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.contBrk 1) regs₂) :
    SubExecNat (.node n l r) regs₀ .norm regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqContBrk1 (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmReachesPos_trans h1 h2) hl hr

private theorem subExecNat_nodeSeqContBrkEsc {n d : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.contBrk (d + 2)) regs₂) :
    SubExecNat (.node n l r) regs₀ (.contBrk (d + 1)) regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqContBrkEsc (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmReachesPos_trans h1 h2) hl hr

/-! ## 3. Constructive `registerDAG` Block Proofs (`registerNode_3 .. registerNode_146`) on `ℕ` -/

private theorem registerNode_3_zero (np t w a d h s2 pl : ℕ) :
    SubExecNat registerNode_3 (ZF171.VM.registers np t w a d h 0 s2 pl) .norm (ZF171.VM.registers np t w a d h 0 s2 pl) :=
  subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨6, by decide⟩ rfl)

private theorem registerNode_3_succ (np t w a d h v s2 pl : ℕ) :
    SubExecNat registerNode_3 (ZF171.VM.registers np t w a d h (v + 1) s2 pl) (.cont 1)
      (ZF171.VM.registers np t w a d h v s2 pl) := by
  have hdec : SubExecNat registerNode_1 (ZF171.VM.registers np t w a d h (v + 1) s2 pl) .norm
      (ZF171.VM.registers np t w a d h v s2 pl) :=
    subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
  exact subExecNat_nodeSeqContEsc hdec (subExecNat_continueTo 2 _)

private theorem registerNode_5_zero (np t w a d h s2 pl : ℕ) :
    SubExecNat registerNode_5 (ZF171.VM.registers np t w a d h 0 s2 pl) (.brk 1) (ZF171.VM.registers np t w a d h 0 s2 pl) :=
  subExecNat_nodeSeqBrk (by decide) (registerNode_3_zero np t w a d h s2 pl) (subExecNat_breakTo 1 _)

private theorem registerNode_5_succ (np t w a d h v s2 pl : ℕ) :
    SubExecNat registerNode_5 (ZF171.VM.registers np t w a d h (v + 1) s2 pl) (.cont 1)
      (ZF171.VM.registers np t w a d h v s2 pl) :=
  subExecNat_nodeLeftCont (by decide) (registerNode_3_succ np t w a d h v s2 pl)

private theorem registerNode_6_runs (np t w a d s2 pl : ℕ) (h s1 : ℕ) :
    (h = s1 → SubExecNat registerNode_6 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w a d 0 0 s2 pl)) ∧
    (h ≠ s1 →
      (∃ h' : ℕ, SubExecNat registerNode_6 (ZF171.VM.registers np t w a d h s1 s2 pl) (.brk 1)
        (ZF171.VM.registers np t w a d h' 0 s2 pl)) ∨
      (∃ s1' : ℕ, 0 < s1' ∧ SubExecNat registerNode_6 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
        (ZF171.VM.registers np t w a d 0 s1' s2 pl))) := by
  have heq_case : ∀ n : ℕ, SubExecNat registerNode_6 (ZF171.VM.registers np t w a d n n s2 pl) .norm
      (ZF171.VM.registers np t w a d 0 0 s2 pl) := by
    intro n; induction n with
    | zero => exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨5, by decide⟩ rfl)
    | succ m ih =>
      have hdec : SubExecNat registerNode_0 (ZF171.VM.registers np t w a d (m + 1) (m + 1) s2 pl) .norm
          (ZF171.VM.registers np t w a d m (m + 1) s2 pl) :=
        subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .hypothesis ⟨_, _, _, _, _, _, _, _, _⟩ _))
      exact subExecNat_nodeSeqContLoop hdec (registerNode_5_succ np t w a d m m s2 pl) ih
  have hlt_case : ∀ n d1 : ℕ, SubExecNat registerNode_6 (ZF171.VM.registers np t w a d n (n + d1) s2 pl) .norm
      (ZF171.VM.registers np t w a d 0 d1 s2 pl) := by
    intro n d1; induction n with
    | zero =>
      simp only [Nat.zero_add]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨5, by
        decide⟩ rfl)
    | succ m ih =>
      have hdec : SubExecNat registerNode_0 (ZF171.VM.registers np t w a d (m + 1) (m + 1 + d1) s2 pl) .norm
          (ZF171.VM.registers np t w a d m (m + 1 + d1) s2 pl) :=
        subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .hypothesis ⟨_, _, _, _, _, _, _, _, _⟩ _))
      have h5 : SubExecNat registerNode_5 (ZF171.VM.registers np t w a d m (m + 1 + d1) s2 pl) (.cont 1)
          (ZF171.VM.registers np t w a d m (m + d1) s2 pl) := by
        rw [show m + 1 + d1 = m + d1 + 1 by omega]
        exact registerNode_5_succ np t w a d m (m + d1) s2 pl
      exact subExecNat_nodeSeqContLoop hdec h5 ih
  have hgt_case : ∀ n d1 : ℕ,
    SubExecNat registerNode_6 (ZF171.VM.registers np t w a d (n + (d1 + 1)) n s2 pl) (.brk 1)
      (ZF171.VM.registers np t w a d d1 0 s2 pl) := by
    intro n d1; induction n with
    | zero =>
      simp only [Nat.zero_add]
      have hdec : SubExecNat registerNode_0 (ZF171.VM.registers np t w a d (d1 + 1) 0 s2 pl) .norm
          (ZF171.VM.registers np t w a d d1 0 s2 pl) :=
        subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .hypothesis ⟨_, _, _, _, _, _, _, _, _⟩ _))
      exact subExecNat_nodeSeqBrk (by decide) hdec (registerNode_5_zero np t w a d d1 s2 pl)
    | succ m ih =>
      have hdec : SubExecNat registerNode_0 (ZF171.VM.registers np t w a d (m + 1 + (d1 + 1)) (m + 1) s2 pl) .norm
          (ZF171.VM.registers np t w a d (m + (d1 + 1)) (m + 1) s2 pl) := by
        rw [show m + 1 + (d1 + 1) = (m + (d1 + 1)) + 1 by omega]
        exact subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .hypothesis ⟨_, _, _, _, _, _, _, _, _⟩ _))
      exact subExecNat_nodeSeqContLoop hdec (registerNode_5_succ np t w a d (m + (d1 + 1)) m s2 pl) ih
  constructor
  · rintro rfl; exact heq_case h
  · intro hne
    by_cases hlt : h < s1
    · refine Or.inr ⟨s1 - h, by omega, ?_⟩
      simpa [show h + (s1 - h) = s1 by omega] using hlt_case h (s1 - h)
    · refine Or.inl ⟨h - s1 - 1, ?_⟩
      simpa [show s1 + (h - s1 - 1 + 1) = h by omega] using hgt_case s1 (h - s1 - 1)

private theorem registerNode_9_runs (np t w a d s1 s2 pl : ℕ) (h : ℕ) :
    SubExecNat registerNode_9 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w a d 0 s1 s2 pl) := by
  induction h with
  | zero => exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨5, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_0 (ZF171.VM.registers np t w a d (m + 1) s1 s2 pl) .norm
        (ZF171.VM.registers np t w a d m s1 s2 pl) :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .hypothesis ⟨_, _, _, _, _, _, _, _, _⟩ _))
    exact subExecNat_nodeSeqContLoop hdec (subExecNat_continueTo 1 _) ih

private theorem registerNode_10_runs (np t w a d s2 pl : ℕ) (h s1 : ℕ) :
    SubExecNat registerNode_10 (ZF171.VM.registers np t w a d h s1 s2 pl) (.brk 1)
      (ZF171.VM.registers np t w a d 0 0 s2 pl) := by
  induction s1 generalizing h with
  | zero =>
    exact subExecNat_nodeSeqBrk (by decide) (registerNode_9_runs np t w a d 0 s2 pl h)
      (registerNode_5_zero np t w a d 0 s2 pl)
  | succ m ih =>
    exact subExecNat_nodeSeqContLoop (registerNode_9_runs np t w a d (m + 1) s2 pl h)
      (registerNode_5_succ np t w a d 0 m s2 pl) (ih 0)

private theorem registerNode_11_runs (np t w a d h s1 s2 pl : ℕ) :
    (h = s1 → SubExecNat registerNode_11 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w a d 0 0 s2 pl)) ∧
    (h ≠ s1 → SubExecNat registerNode_11 (ZF171.VM.registers np t w a d h s1 s2 pl) (.brk 1)
      (ZF171.VM.registers np t w a d 0 0 s2 pl)) := by
  constructor
  · intro heq
    have h6 := (registerNode_6_runs np t w a d s2 pl h s1).1 heq
    exact subExecNat_nodeLeftBrk1 (subExecNat_nodeSeqBrk (by decide) h6 (subExecNat_decZero ⟨6, by
      decide⟩ rfl))
  · intro hne
    rcases (registerNode_6_runs np t w a d s2 pl h s1).2 hne with ⟨h', h6⟩ | ⟨s1', hs1', h6⟩
    · exact subExecNat_nodeSeqBrk (by decide) (subExecNat_nodeLeftBrk1 h6)
        (registerNode_10_runs np t w a d s2 pl h' 0)
    · cases s1' with
      | zero => cases hs1'
      | succ v' =>
        have hdec : SubExecNat registerNode_1 (ZF171.VM.registers np t w a d 0 (v' + 1) s2 pl) .norm
            (ZF171.VM.registers np t w a d 0 v' s2 pl) :=
          subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
        exact subExecNat_nodeSeqBrk (by decide) (subExecNat_nodeSeqNorm h6 hdec)
          (registerNode_10_runs np t w a d s2 pl 0 v')

private theorem registerNode_19_runs (np t w a d h pl : ℕ) (s1 s2 : ℕ) :
    SubExecNat registerNode_19 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w a d h (s1 + s2) 0 pl) := by
  induction s2 generalizing s1 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨7, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_17 (ZF171.VM.registers np t w a d h s1 (m + 1) pl) .norm
        (ZF171.VM.registers np t w a d h s1 m pl) :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₂ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hinc : SubExecNat registerNode_18 (ZF171.VM.registers np t w a d h s1 m pl) (.cont 1)
        (ZF171.VM.registers np t w a d h (s1 + 1) m pl) :=
      subExecNat_incContinue_eq (d := 1) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have ih' := ih (s1 + 1); rw [show s1 + 1 + m = s1 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem registerNode_25_runs (np t a d h s1 pl : ℕ) (w s2 : ℕ) :
    SubExecNat registerNode_25 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t (w + s2) a d h s1 0 pl) := by
  induction s2 generalizing w with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨7, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_17 (ZF171.VM.registers np t w a d h s1 (m + 1) pl) .norm
        (ZF171.VM.registers np t w a d h s1 m pl) :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₂ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hinc : SubExecNat registerNode_24 (ZF171.VM.registers np t w a d h s1 m pl) (.cont 1)
        (ZF171.VM.registers np t (w + 1) a d h s1 m pl) :=
      subExecNat_incContinue_eq (d := 1) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .stack ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have ih' := ih (w + 1); rw [show w + 1 + m = w + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem registerNode_28_runs (np t w a d pl : ℕ) (h s1 s2 : ℕ) :
    SubExecNat registerNode_28 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w a d (h + s1) 0 s2 pl) := by
  induction s1 generalizing h with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨6, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_1 (ZF171.VM.registers np t w a d h (m + 1) s2 pl) .norm
        (ZF171.VM.registers np t w a d h m s2 pl) :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hinc : SubExecNat registerNode_27 (ZF171.VM.registers np t w a d h m s2 pl) (.cont 1)
        (ZF171.VM.registers np t w a d (h + 1) m s2 pl) :=
      subExecNat_incContinue_eq (d := 1) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .hypothesis ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have ih' := ih (h + 1); rw [show h + 1 + m = h + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem registerNode_16_zero (np t w a d h s2 pl : ℕ) :
    SubExecNat registerNode_16 (ZF171.VM.registers np t w a d h 0 s2 pl) .norm
      (ZF171.VM.registers np t w a d h 0 s2 pl) :=
  subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨6, by decide⟩ rfl)

private theorem registerNode_16_succ (np t w a d h c s2 pl : ℕ) :
    SubExecNat registerNode_16 (ZF171.VM.registers np t w a d h (c + 1) s2 pl) (.cont 1)
      (ZF171.VM.registers np t w a d h c (s2 + 1) pl) := by
  have hdec : SubExecNat registerNode_1 (ZF171.VM.registers np t w a d h (c + 1) s2 pl) .norm
      (ZF171.VM.registers np t w a d h c s2 pl) :=
    subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
  have hinc : SubExecNat registerNode_15 (ZF171.VM.registers np t w a d h c s2 pl) (.cont 2)
      (ZF171.VM.registers np t w a d h c (s2 + 1) pl) :=
    subExecNat_incContinue_eq (d := 2) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₂ ⟨_, _, _, _, _, _, _, _, _⟩ _))
  exact subExecNat_nodeSeqContEsc hdec hinc

private theorem registerNode_22_step_zero (np t w a d h s2 pl : ℕ) :
    SubExecNat registerNode_22 (ZF171.VM.registers np t w a d h 0 s2 pl) (.cont 1)
      (ZF171.VM.registers np t w a d h (s2 + 1) 0 pl) := by
  have h19 := registerNode_19_runs np t w a d h pl 0 s2
  rw [Nat.zero_add] at h19
  have h20 : SubExecNat registerNode_20 (ZF171.VM.registers np t w a d h 0 s2 pl) .norm
      (ZF171.VM.registers np t w a d h s2 0 pl) :=
    subExecNat_nodeSeqNorm (registerNode_16_zero np t w a d h s2 pl) h19
  have hinc : SubExecNat registerNode_21 (ZF171.VM.registers np t w a d h s2 0 pl) (.cont 2)
      (ZF171.VM.registers np t w a d h (s2 + 1) 0 pl) :=
    subExecNat_incContinue_eq (d := 2) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
  exact subExecNat_nodeSeqContEsc h20 hinc

private theorem registerNode_22_step_succ (np t w a d h c s2 pl : ℕ) :
    SubExecNat registerNode_22 (ZF171.VM.registers np t w a d h (c + 1) s2 pl) (.cont 1)
      (ZF171.VM.registers np t w a d h c (s2 + 1) pl) :=
  subExecNat_nodeLeftCont (by decide)
    (subExecNat_nodeLeftCont (by decide) (registerNode_16_succ np t w a d h c s2 pl))

private theorem registerNode_23_le (np t a d_r h pl : ℕ) :
    ∀ k c s2 : ℕ, k ≤ c →
      SubExecNat registerNode_23 (ZF171.VM.registers np t k a d_r h c s2 pl) .norm
        (ZF171.VM.registers np t 0 a d_r h (c - k) (s2 + k) pl) := by
  intro k; induction k with
  | zero =>
    intro c s2 _; simp only [Nat.sub_zero,
      Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨2, by decide⟩ rfl)
  | succ m ih =>
    intro c s2 hle
    cases c with
    | zero => exact False.elim (Nat.not_succ_le_zero m hle)
    | succ c' =>
      have hdec : SubExecNat registerNode_14 (ZF171.VM.registers np t (m + 1) a d_r h (c' + 1) s2 pl) .norm
          (ZF171.VM.registers np t m a d_r h (c' + 1) s2 pl) :=
        subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .stack ⟨_, _, _, _, _, _, _, _, _⟩ _))
      have h22 := registerNode_22_step_succ np t m a d_r h c' s2 pl
      have ih' := ih c' (s2 + 1) (by omega)
      rw [show c' - m = c' + 1 - (m + 1) by omega, show s2 + 1 + m = s2 + (m + 1) by omega] at ih'
      exact subExecNat_nodeSeqContLoop hdec h22 ih'

private theorem registerNode_23_step_diag (np t a d_r h pl : ℕ) :
    ∀ c s2 k' r1 r2 : ℕ,
      SubExecNat registerNode_23 (ZF171.VM.registers np t k' a d_r h (c + s2 + 1) 0 pl) .norm
        (ZF171.VM.registers np t 0 a d_r h r1 r2 pl) →
      SubExecNat registerNode_23 (ZF171.VM.registers np t (k' + (c + 1)) a d_r h c s2 pl) .norm
        (ZF171.VM.registers np t 0 a d_r h r1 r2 pl) := by
  intro c; induction c with
  | zero =>
    intro s2 k' r1 r2 hnx
    have hdec : SubExecNat registerNode_14 (ZF171.VM.registers np t (k' + 1) a d_r h 0 s2 pl) .norm
        (ZF171.VM.registers np t k' a d_r h 0 s2 pl) :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .stack ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have h22 := registerNode_22_step_zero np t k' a d_r h s2 pl
    rw [Nat.zero_add] at hnx; exact subExecNat_nodeSeqContLoop hdec h22 hnx
  | succ m ih =>
    intro s2 k' r1 r2 hnx
    have hdec : SubExecNat registerNode_14 (ZF171.VM.registers np t (k' + (m + 1 + 1)) a d_r h (m + 1) s2 pl) .norm
        (ZF171.VM.registers np t (k' + (m + 1)) a d_r h (m + 1) s2 pl) := by
      rw [show k' + (m + 1 + 1) = (k' + (m + 1)) + 1 by omega]
      exact subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .stack ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have h22 := registerNode_22_step_succ np t (k' + (m + 1)) a d_r h m s2 pl
    have ih' :=
      ih (s2 + 1) k' r1 r2 (by rw [show m + (s2 + 1) + 1 = m + 1 + s2 + 1 by omega]; exact hnx)
    exact subExecNat_nodeSeqContLoop hdec h22 ih'

private theorem registerNode_23_diag (np t a d_r h pl w : ℕ) :
    SubExecNat registerNode_23 (ZF171.VM.registers np t w a d_r h 0 0 pl) .norm
      (ZF171.VM.registers np t 0 a d_r h (Cantor.unpairLeft w) (Cantor.unpairRight w) pl) := by
  set x := Cantor.unpairLeft w; set y := Cantor.unpairRight w
  have hw_eq : Cantor.triangle (x + y) + y = w := by
    simpa only [x, y, Cantor.unpairLeft, Cantor.unpairRight, ← Cantor.pair_as_triangle]
      using Cantor.pair_unpair w
  have hloop : ∀ rem d : ℕ, d + rem = x + y →
      SubExecNat registerNode_23 (ZF171.VM.registers np t (Cantor.triangle (x + y) - Cantor.triangle d + y) a d_r h d 0 pl) .norm
        (ZF171.VM.registers np t 0 a d_r h x y pl) := by
    intro rem; induction rem with
    | zero =>
      intro d hd
      have hdeq : d = x + y := by omega
      subst hdeq
      have hle23 := registerNode_23_le np t a d_r h pl y (x + y) 0 (by omega)
      simp only [show x + y - y = x by omega, Nat.zero_add] at hle23
      simp only [Nat.sub_self, Nat.zero_add]; exact hle23
    | succ m ih =>
      intro d hd
      have htle : Cantor.triangle (d + 1) ≤ Cantor.triangle (x + y) := Cantor.triangle_monotone (by omega)
      have hts : Cantor.triangle (d + 1) = Cantor.triangle d + d + 1 := Cantor.triangle_succ d
      have hk : Cantor.triangle (x + y) - Cantor.triangle d + y = (Cantor.triangle (x + y) - Cantor.triangle (d + 1) + y) + (d + 1) := by omega
      rw [hk]
      exact registerNode_23_step_diag np t a d_r h pl d 0 (Cantor.triangle (x + y) - Cantor.triangle (d + 1) + y) x y
        (ih (d + 1) (by omega))
  have hl := hloop (x + y) 0 (by omega); simp only [Cantor.triangle_zero, Nat.sub_zero, hw_eq] at hl; exact hl

private theorem registerNode_26_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_26 (ZF171.VM.registers np t w a d h 0 0 pl) .norm
      (ZF171.VM.registers np t (Cantor.unpairRight w) a d h (Cantor.unpairLeft w) 0 pl) := by
  have h23 := registerNode_23_diag np t a d h pl w
  have h25 := registerNode_25_runs np t a d h (Cantor.unpairLeft w) pl 0 (Cantor.unpairRight w)
  rw [Nat.zero_add] at h25
  exact subExecNat_nodeSeqNorm h23 h25

private theorem registerNode_29_runs (np t w a d pl : ℕ) :
    SubExecNat registerNode_29 (ZF171.VM.registers np t w a d 0 0 0 pl) .norm
      (ZF171.VM.registers np t (Cantor.unpairRight w) a d (Cantor.unpairLeft w) 0 0 pl) := by
  have h26 := registerNode_26_runs np t w a d 0 pl
  have h28 := registerNode_28_runs np t (Cantor.unpairRight w) a d pl 0 (Cantor.unpairLeft w) 0
  rw [Nat.zero_add] at h28
  exact subExecNat_nodeSeqNorm h26 h28

private theorem registerNode_30_runs (np t w a d h s1 pl : ℕ) :
    (h = s1 → SubExecNat registerNode_30 (ZF171.VM.registers np t w a d h s1 0 pl) .halt
      (ZF171.VM.registers np t w a d 0 0 0 pl)) ∧
    (h ≠ s1 → SubExecNat registerNode_30 (ZF171.VM.registers np t w a d h s1 0 pl) .norm
      (ZF171.VM.registers np t (Cantor.unpairRight w) a d (Cantor.unpairLeft w) 0 0 pl)) := by
  constructor
  · intro heq
    exact subExecNat_nodeLeftHalt (subExecNat_nodeSeqHalt
      ((registerNode_11_runs np t w a d h s1 0 pl).1 heq) (subExecNat_halt _))
  · intro hne
    exact subExecNat_nodeSeqNorm
      (subExecNat_nodeLeftBrk1 ((registerNode_11_runs np t w a d h s1 0 pl).2 hne))
      (registerNode_29_runs np t w a d pl)

private theorem registerNode_36_runs (t w a d h pl : ℕ) (np s1 s2 : ℕ) :
    SubExecNat registerNode_36 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers 0 t w a d h (s1 + np) (s2 + np) pl) := by
  induction np generalizing s1 s2 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨0, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_33 (ZF171.VM.registers (m + 1) t w a d h s1 s2 pl) .norm
        (ZF171.VM.registers m t w a d h s1 s2 pl) :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .candidate ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hinc7 : SubExecNat registerNode_34 (ZF171.VM.registers m t w a d h s1 s2 pl) .norm
        (ZF171.VM.registers m t w a d h s1 (s2 + 1) pl) :=
      subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₂ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hinc6 : SubExecNat registerNode_21 (ZF171.VM.registers m t w a d h s1 (s2 + 1) pl) (.cont 2)
        (ZF171.VM.registers m t w a d h (s1 + 1) (s2 + 1) pl) :=
      subExecNat_incContinue_eq (d := 2) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have ih' := ih (s1 + 1) (s2 + 1)
    rw [show s1 + 1 + m = s1 + (m + 1) by omega, show s2 + 1 + m = s2 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec (subExecNat_nodeSeqContEsc hinc7 hinc6) ih'

private theorem registerNode_39_runs (t w a d h s2 pl : ℕ) (s1 np : ℕ) :
    SubExecNat registerNode_39 (ZF171.VM.registers np t w a d h s1 s2 pl) (.contBrk 1)
      (ZF171.VM.registers (np + s1 + 1) t w a d h 0 s2 pl) := by
  induction s1 generalizing np with
  | zero =>
    have hinc0 : SubExecNat registerNode_37 (ZF171.VM.registers np t w a d h 0 s2 pl) .norm
        (ZF171.VM.registers (np + 1) t w a d h 0 s2 pl) :=
      subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .candidate ⟨_, _, _, _, _, _, _, _, _⟩ _))
    rw [Nat.add_zero]
    exact subExecNat_nodeSeqContBrkEsc hinc0 (subExecNat_decCont1_zero ⟨6, by decide⟩ rfl)
  | succ m ih =>
    have hinc0 : SubExecNat registerNode_37 (ZF171.VM.registers np t w a d h (m + 1) s2 pl) .norm
        (ZF171.VM.registers (np + 1) t w a d h (m + 1) s2 pl) :=
      subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .candidate ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hdec6 : SubExecNat registerNode_38 (ZF171.VM.registers (np + 1) t w a d h (m + 1) s2 pl) (.cont 1)
        (ZF171.VM.registers (np + 1) t w a d h m s2 pl) :=
      subExecNat_decCont1_succ_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have ih' := ih (np + 1)
    rw [show np + 1 + m + 1 = np + (m + 1) + 1 by omega] at ih'
    exact subExecNat_nodeSeqContLoop hinc0 hdec6 ih'

private theorem registerNode_41_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_41 (ZF171.VM.registers np t w a d h 0 0 pl) .norm
      (ZF171.VM.registers (if pl = 0 then np + 1 else np) t w a d h 0 (if pl = 0 then np else 0) (pl - 1)) :=
        by
  cases pl with
  | zero =>
    simp only [↓reduceIte]
    have h32 : SubExecNat registerNode_32 (ZF171.VM.registers np t w a d h 0 0 0) .norm
        (ZF171.VM.registers np t w a d h 0 0 0) :=
      subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨8, by decide⟩ rfl)
    have h36 := registerNode_36_runs t w a d h 0 np 0 0
    have h39 := registerNode_39_runs t w a d h np 0 np 0
    simp only [Nat.zero_add] at h36 h39
    exact subExecNat_nodeSeqNorm h32 (subExecNat_nodeSeqContBrk1 h36 h39)
  | succ p =>
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hdec : SubExecNat registerNode_31 (ZF171.VM.registers np t w a d h 0 0 (p + 1)) .norm
        (ZF171.VM.registers np t w a d h 0 0 p) :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .pending ⟨_, _, _, _, _, _, _, _, _⟩ _))
    exact subExecNat_nodeLeftBrk1 (subExecNat_nodeSeqBrk (by decide) hdec (subExecNat_breakTo 1 _))

private theorem registerNode_42_le (np t w a d h : ℕ) :
    ∀ k c s2 : ℕ, k ≤ c →
      SubExecNat registerNode_42 (ZF171.VM.registers np t w a d h c s2 k) .norm
        (ZF171.VM.registers np t w a d h (c - k) (s2 + k) 0) := by
  intro k; induction k with
  | zero =>
    intro c s2 _; simp only [Nat.sub_zero,
      Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨8, by decide⟩ rfl)
  | succ m ih =>
    intro c s2 hle
    cases c with
    | zero => exact False.elim (Nat.not_succ_le_zero m hle)
    | succ c' =>
      have hdec : SubExecNat registerNode_31 (ZF171.VM.registers np t w a d h (c' + 1) s2 (m + 1)) .norm
          (ZF171.VM.registers np t w a d h (c' + 1) s2 m) :=
        subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .pending ⟨_, _, _, _, _, _, _, _, _⟩ _))
      have h22 := registerNode_22_step_succ np t w a d h c' s2 m
      have ih' := ih c' (s2 + 1) (by omega)
      rw [show c' - m = c' + 1 - (m + 1) by omega, show s2 + 1 + m = s2 + (m + 1) by omega] at ih'
      exact subExecNat_nodeSeqContLoop hdec h22 ih'

private theorem registerNode_42_step_diag (np t w a d h : ℕ) :
    ∀ c s2 k' r1 r2 : ℕ,
      SubExecNat registerNode_42 (ZF171.VM.registers np t w a d h (c + s2 + 1) 0 k') .norm
        (ZF171.VM.registers np t w a d h r1 r2 0) →
      SubExecNat registerNode_42 (ZF171.VM.registers np t w a d h c s2 (k' + (c + 1))) .norm
        (ZF171.VM.registers np t w a d h r1 r2 0) := by
  intro c; induction c with
  | zero =>
    intro s2 k' r1 r2 hnx
    have hdec : SubExecNat registerNode_31 (ZF171.VM.registers np t w a d h 0 s2 (k' + 1)) .norm
        (ZF171.VM.registers np t w a d h 0 s2 k') :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .pending ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have h22 := registerNode_22_step_zero np t w a d h s2 k'
    rw [Nat.zero_add] at hnx; exact subExecNat_nodeSeqContLoop hdec h22 hnx
  | succ m ih =>
    intro s2 k' r1 r2 hnx
    have hdec : SubExecNat registerNode_31 (ZF171.VM.registers np t w a d h (m + 1) s2 (k' + (m + 1 + 1))) .norm
        (ZF171.VM.registers np t w a d h (m + 1) s2 (k' + (m + 1))) := by
      rw [show k' + (m + 1 + 1) = (k' + (m + 1)) + 1 by omega]
      exact subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .pending ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have h22 := registerNode_22_step_succ np t w a d h m s2 (k' + (m + 1))
    have ih' :=
      ih (s2 + 1) k' r1 r2 (by rw [show m + (s2 + 1) + 1 = m + 1 + s2 + 1 by omega]; exact hnx)
    exact subExecNat_nodeSeqContLoop hdec h22 ih'

private theorem registerNode_42_diag (np t w a d h pl : ℕ) :
    SubExecNat registerNode_42 (ZF171.VM.registers np t w a d h 0 0 pl) .norm
      (ZF171.VM.registers np t w a d h (Cantor.unpairLeft pl) (Cantor.unpairRight pl) 0) := by
  set x := Cantor.unpairLeft pl; set y := Cantor.unpairRight pl
  have hpl_eq : Cantor.triangle (x + y) + y = pl := by
    simpa only [x, y, Cantor.unpairLeft, Cantor.unpairRight, ← Cantor.pair_as_triangle]
      using Cantor.pair_unpair pl
  have hloop : ∀ rem d_l : ℕ, d_l + rem = x + y →
      SubExecNat registerNode_42 (ZF171.VM.registers np t w a d h d_l 0 (Cantor.triangle (x + y) - Cantor.triangle d_l + y)) .norm
        (ZF171.VM.registers np t w a d h x y 0) := by
    intro rem; induction rem with
    | zero =>
      intro d_l hd
      have hdeq : d_l = x + y := by omega
      subst hdeq
      have hle42 := registerNode_42_le np t w a d h y (x + y) 0 (by omega)
      simp only [show x + y - y = x by omega, Nat.zero_add] at hle42
      simp only [Nat.sub_self, Nat.zero_add]; exact hle42
    | succ m ih =>
      intro d_l hd
      have htle : Cantor.triangle (d_l + 1) ≤ Cantor.triangle (x + y) := Cantor.triangle_monotone (by omega)
      have hts : Cantor.triangle (d_l + 1) = Cantor.triangle d_l + d_l + 1 := Cantor.triangle_succ d_l
      have hk : Cantor.triangle (x + y) - Cantor.triangle d_l + y = (Cantor.triangle (x + y) - Cantor.triangle (d_l + 1) + y) + (d_l + 1) := by
        omega
      rw [hk]
      exact registerNode_42_step_diag np t w a d h d_l 0 (Cantor.triangle (x + y) - Cantor.triangle (d_l + 1) + y) x y
        (ih (d_l + 1) (by omega))
  have hl := hloop (x + y) 0 (by omega); simp only [Cantor.triangle_zero, Nat.sub_zero, hpl_eq] at hl; exact hl

private theorem registerNode_44_runs (np t w a d h s1 : ℕ) (pl s2 : ℕ) :
    SubExecNat registerNode_44 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w a d h s1 0 (pl + s2)) := by
  induction s2 generalizing pl with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨7, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_17 (ZF171.VM.registers np t w a d h s1 (m + 1) pl) .norm
        (ZF171.VM.registers np t w a d h s1 m pl) :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₂ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hinc : SubExecNat registerNode_43 (ZF171.VM.registers np t w a d h s1 m pl) (.cont 1)
        (ZF171.VM.registers np t w a d h s1 m (pl + 1)) :=
      subExecNat_incContinue_eq (d := 1) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .pending ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have ih' := ih (pl + 1); rw [show pl + 1 + m = pl + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem registerNode_45_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_45 (ZF171.VM.registers np t w a d h 0 0 pl) .norm
      (ZF171.VM.registers np t w a d h (Cantor.unpairLeft pl) 0 (Cantor.unpairRight pl)) := by
  have h42 := registerNode_42_diag np t w a d h pl
  have h44 := registerNode_44_runs np t w a d h (Cantor.unpairLeft pl) 0 (Cantor.unpairRight pl)
  rw [Nat.zero_add] at h44
  exact subExecNat_nodeSeqNorm h42 h44

private theorem registerNode_47_runs (np t w d h s2 pl : ℕ) (a s1 : ℕ) :
    SubExecNat registerNode_47 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w (a + s1) d h 0 s2 pl) := by
  induction s1 generalizing a with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨6, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_1 (ZF171.VM.registers np t w a d h (m + 1) s2 pl) .norm
        (ZF171.VM.registers np t w a d h m s2 pl) :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hinc : SubExecNat registerNode_46 (ZF171.VM.registers np t w a d h m s2 pl) (.cont 1)
        (ZF171.VM.registers np t w (a + 1) d h m s2 pl) :=
      subExecNat_incContinue_eq (d := 1) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .parameter ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have ih' := ih (a + 1); rw [show a + 1 + m = a + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem registerNode_49_runs (np t w d h pl : ℕ) :
    let code := if pl = 0 then Cantor.pair 0 np else pl - 1
  let np' := if pl = 0 then np + 1 else np
  SubExecNat registerNode_49 (ZF171.VM.registers np t w 0 d h 0 0 pl) .norm
    (ZF171.VM.registers np' t w (Cantor.unpairLeft code) d h 0 0 (Cantor.unpairRight code)) := by
  intro code np'
  have h41 := registerNode_41_runs np t w 0 d h pl
  cases pl with
  | zero =>
    simp only [↓reduceIte, Nat.zero_sub] at h41
    have h42 := registerNode_42_le (np + 1) t w 0 d h 0 0 np (Nat.le_refl 0)
    have h44 := registerNode_44_runs (np + 1) t w 0 d h 0 0 np
    have h47 := registerNode_47_runs (np + 1) t w d h 0 np 0 0
    simp only [Nat.zero_sub, Nat.add_zero, Nat.zero_add] at h42 h44 h47
    simp only [code, np', ↓reduceIte, Cantor.unpairLeft_pair, Cantor.unpairRight_pair]
    exact subExecNat_nodeSeqNorm h41
        (subExecNat_nodeSeqNorm (subExecNat_nodeSeqNorm h42 h44) h47)
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one] at h41
    have h45 := registerNode_45_runs np t w 0 d h k
    have h47 := registerNode_47_runs np t w d h 0 (Cantor.unpairRight k) 0 (Cantor.unpairLeft k)
    rw [Nat.zero_add] at h47
    simp only [code, np', Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
    exact subExecNat_nodeSeqNorm h41 (subExecNat_nodeSeqNorm h45 h47)

private theorem registerNode_51_runs (np t a d h s2 pl : ℕ) (w s1 : ℕ) :
    SubExecNat registerNode_51 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t 0 a d h (s1 + w) s2 pl) := by
  induction w generalizing s1 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨2, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_14 (ZF171.VM.registers np t (m + 1) a d h s1 s2 pl) .norm
        (ZF171.VM.registers np t m a d h s1 s2 pl) :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .stack ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hinc : SubExecNat registerNode_18 (ZF171.VM.registers np t m a d h s1 s2 pl) (.cont 1)
        (ZF171.VM.registers np t m a d h (s1 + 1) s2 pl) :=
      subExecNat_incContinue_eq (d := 1) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have ih' := ih (s1 + 1); rw [show s1 + 1 + m = s1 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem registerNode_54_runs (np w a d h s2 pl : ℕ) (t s1 : ℕ) :
    SubExecNat registerNode_54 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np 0 w a d h (s1 + t) s2 pl) := by
  induction t generalizing s1 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨1, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_53 (ZF171.VM.registers np (m + 1) w a d h s1 s2 pl) .norm
        (ZF171.VM.registers np m w a d h s1 s2 pl) :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hinc : SubExecNat registerNode_18 (ZF171.VM.registers np m w a d h s1 s2 pl) (.cont 1)
        (ZF171.VM.registers np m w a d h (s1 + 1) s2 pl) :=
      subExecNat_incContinue_eq (d := 1) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have ih' := ih (s1 + 1); rw [show s1 + 1 + m = s1 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem registerNode_56_step_succ (np t w ar d h c s2 pl : ℕ) :
    SubExecNat registerNode_56 (ZF171.VM.registers np t w ar d h (c + 1) s2 pl) (.cont 1)
      (ZF171.VM.registers np t w ar d h c (s2 + 1) pl) :=
  subExecNat_nodeLeftCont (by decide)
    (subExecNat_nodeLeftCont (by decide) (registerNode_16_succ np t w ar d h c s2 pl))

private theorem registerNode_56_zero_zero (np w ar d h k pl : ℕ) :
    SubExecNat registerNode_56 (ZF171.VM.registers np 0 w ar d h 0 k pl) (.contBrk 1)
      (ZF171.VM.registers np 0 w ar d h 0 k pl) := by
  have h54 := registerNode_54_runs np w ar d h k pl 0 0
  rw [Nat.add_zero] at h54
  have h55 : SubExecNat registerNode_55 (ZF171.VM.registers np 0 w ar d h 0 k pl) .norm
      (ZF171.VM.registers np 0 w ar d h 0 k pl) :=
    subExecNat_nodeSeqNorm (registerNode_16_zero np 0 w ar d h k pl) h54
  exact subExecNat_nodeSeqContBrkEsc h55 (subExecNat_decCont1_zero ⟨6, by decide⟩ rfl)

private theorem registerNode_57_drain (np w ar d h pl : ℕ) :
    ∀ s1 t k r_end,
      SubExecNat registerNode_56 (ZF171.VM.registers np 0 w ar d h (t + s1) (k + s1) pl) (.contBrk 1) r_end →
      SubExecNat registerNode_57 (ZF171.VM.registers np t w ar d h s1 k pl) .norm r_end := by
  intro s1; induction s1 with
  | zero =>
    intro t k r_end h56_end
    simp only [Nat.add_zero] at h56_end
    have hinc1 : SubExecNat registerNode_52 (ZF171.VM.registers np t w ar d h 0 k pl) .norm
        (ZF171.VM.registers np (t + 1) w ar d h 0 k pl) :=
      subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have h54 := registerNode_54_runs np w ar d h k pl (t + 1) 0
    rw [Nat.zero_add] at h54
    have h55 : SubExecNat registerNode_55 (ZF171.VM.registers np (t + 1) w ar d h 0 k pl) .norm
        (ZF171.VM.registers np 0 w ar d h (t + 1) k pl) :=
      subExecNat_nodeSeqNorm (registerNode_16_zero np (t + 1) w ar d h k pl) h54
    have hdec6 : SubExecNat registerNode_38 (ZF171.VM.registers np 0 w ar d h (t + 1) k pl) (.cont 1)
        (ZF171.VM.registers np 0 w ar d h t k pl) :=
      subExecNat_decCont1_succ_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    exact subExecNat_nodeSeqContBrk1 hinc1 (subExecNat_nodeSeqContLoop h55 hdec6 h56_end)
  | succ m ih =>
    intro t k r_end h56_end
    have hinc1 : SubExecNat registerNode_52 (ZF171.VM.registers np t w ar d h (m + 1) k pl) .norm
        (ZF171.VM.registers np (t + 1) w ar d h (m + 1) k pl) :=
      subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have h56s := registerNode_56_step_succ np (t + 1) w ar d h m k pl
    have ih' := ih (t + 1) (k + 1) r_end
      (by
        rw [show t + 1 + m = t + (m + 1) by omega,
          show k + 1 + m = k + (m + 1) by omega]; exact h56_end)
    exact subExecNat_nodeSeqContLoop hinc1 h56s ih'

/-- `PAIR_CORE_5` (`registerNode_57`): `(t, s1, s2) → (0, 0, s2 + Cantor.pair t s1)`. -/
private theorem registerNode_57_runs (np w ar d h pl : ℕ) (t s1 k : ℕ) :
    SubExecNat registerNode_57 (ZF171.VM.registers np t w ar d h s1 k pl) .norm
      (ZF171.VM.registers np 0 w ar d h 0 (k + Cantor.pair t s1) pl) := by
  have hloop : ∀ S t0 s10 k0 : ℕ, t0 + s10 = S →
      SubExecNat registerNode_57 (ZF171.VM.registers np t0 w ar d h s10 k0 pl) .norm
        (ZF171.VM.registers np 0 w ar d h 0 (k0 + Cantor.pair t0 s10) pl) := by
    intro S; induction S with
    | zero =>
      intro t0 s10 k0 hsum
      have ht0 : t0 = 0 := by omega
      have hs0 : s10 = 0 := by omega
      subst ht0; subst hs0
      have hcp : k0 + Cantor.pair 0 0 = k0 := Nat.add_zero _
      rw [hcp]
      exact registerNode_57_drain np w ar d h pl 0 0 k0 _ (registerNode_56_zero_zero np w ar d h k0 pl)
    | succ m ih =>
      intro t0 s10 k0 hsum
      have hinc1 : SubExecNat registerNode_52 (ZF171.VM.registers np t0 w ar d h s10 k0 pl) .norm
          (ZF171.VM.registers np (t0 + 1) w ar d h s10 k0 pl) :=
        subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _))
      -- Lift the diagonal drain directly on `registerNode_57` via `registerNode_57_step_diag`, since
      -- `(0, m + 1, k0 + s10)` loops `.cont 1` back to `registerNode_57` rather than breaking.
      have hstep_to_next : ∀ c t_c k_c, t_c + c = m + 1 →
          SubExecNat registerNode_57 (ZF171.VM.registers np 0 w ar d h m (k_c + c + 1) pl) .norm
            (ZF171.VM.registers np 0 w ar d h 0 (k0 + Cantor.pair t0 s10) pl) →
          SubExecNat registerNode_57 (ZF171.VM.registers np t_c w ar d h c k_c pl) .norm
            (ZF171.VM.registers np 0 w ar d h 0 (k0 + Cantor.pair t0 s10) pl) := by
        intro c; induction c with
        | zero =>
          intro t_c k_c htc hnx
          simp only [Nat.add_zero] at htc hnx
          have hi := subExecNat_inc_eq (r := ⟨1, by decide⟩)
            ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨np, t_c, w, ar, d, h, 0, k_c, pl⟩ (t_c + 1)))
          have h54 := registerNode_54_runs np w ar d h k_c pl (t_c + 1) 0
          rw [Nat.zero_add] at h54
          have h55 : SubExecNat registerNode_55 (ZF171.VM.registers np (t_c + 1) w ar d h 0 k_c pl) .norm
              (ZF171.VM.registers np 0 w ar d h (t_c + 1) k_c pl) :=
            subExecNat_nodeSeqNorm (registerNode_16_zero np (t_c + 1) w ar d h k_c pl) h54
          have hdec6 : SubExecNat registerNode_38 (ZF171.VM.registers np 0 w ar d h (t_c + 1) k_c pl) (.cont 1)
              (ZF171.VM.registers np 0 w ar d h t_c k_c pl) :=
            subExecNat_decCont1_succ_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
          have h56s : SubExecNat registerNode_56 (ZF171.VM.registers np 0 w ar d h t_c k_c pl) (.cont 1)
              (ZF171.VM.registers np 0 w ar d h m (k_c + 1) pl) := by
            rw [htc]; exact registerNode_56_step_succ np 0 w ar d h m k_c pl
          exact subExecNat_nodeSeqContLoop hi (subExecNat_nodeSeqContLoop h55 hdec6 h56s) hnx
        | succ c' ihc =>
          intro t_c k_c htc hnx
          have hi := subExecNat_inc_eq (r := ⟨1, by decide⟩)
            ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨np, t_c, w, ar, d, h, (c' + 1), k_c, pl⟩ (t_c + 1)))
          have h56s := registerNode_56_step_succ np (t_c + 1) w ar d h c' k_c pl
          have ihc' := ihc (t_c + 1) (k_c + 1) (by omega)
            (by rw [show k_c + 1 + c' + 1 = k_c + (c' + 1) + 1 by omega]; exact hnx)
          exact subExecNat_nodeSeqContLoop hi h56s ihc'
      have ih' := ih 0 m (k0 + s10 + 1) (by omega)
      have hcp : k0 + s10 + 1 + Cantor.pair 0 m = k0 + Cantor.pair t0 s10 := by
        simp only [Cantor.pair_as_triangle, hsum, Nat.zero_add, Cantor.triangle_succ]
        omega
      rw [hcp] at ih'
      exact hstep_to_next s10 t0 k0 hsum ih'
  exact hloop (t + s1) t s1 k rfl

private theorem registerNode_59_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_59 (ZF171.VM.registers np t w a d h 0 0 pl) .norm
      (ZF171.VM.registers np 0 (Cantor.pair t w) a d h 0 0 pl) := by
  have h51 := registerNode_51_runs np t a d h 0 pl w 0
  have h57 := registerNode_57_runs np 0 a d h pl t w 0
  have h25 := registerNode_25_runs np 0 a d h 0 pl 0 (Cantor.pair t w)
  simp only [Nat.zero_add] at h51 h57 h25
  exact subExecNat_nodeSeqNorm h51 (subExecNat_nodeSeqNorm h57 h25)

private theorem registerNode_61_runs (np w a d pl : ℕ) (t h s1 : ℕ) :
    SubExecNat registerNode_61 (ZF171.VM.registers np t w a d h s1 0 pl) .norm
      (ZF171.VM.registers np (t + h) w a d 0 (s1 + h) 0 pl) := by
  induction h generalizing t s1 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨5, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_0 (ZF171.VM.registers np t w a d (m + 1) s1 0 pl) .norm
        (ZF171.VM.registers np t w a d m s1 0 pl) :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .hypothesis ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hinc1 : SubExecNat registerNode_52 (ZF171.VM.registers np t w a d m s1 0 pl) .norm
        (ZF171.VM.registers np (t + 1) w a d m s1 0 pl) :=
      subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hinc6 : SubExecNat registerNode_21 (ZF171.VM.registers np (t + 1) w a d m s1 0 pl) (.cont 2)
        (ZF171.VM.registers np (t + 1) w a d m (s1 + 1) 0 pl) :=
      subExecNat_incContinue_eq (d := 2) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have ih' := ih (t + 1) (s1 + 1)
    rw [show t + 1 + m = t + (m + 1) by omega, show s1 + 1 + m = s1 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec (subExecNat_nodeSeqContEsc hinc1 hinc6) ih'

private theorem registerNode_62_runs (np t w a d h s1 pl : ℕ) :
    SubExecNat registerNode_62 (ZF171.VM.registers np t w a d h s1 0 pl) .norm
      (ZF171.VM.registers np (t + h) w a d (s1 + h) 0 0 pl) := by
  have h61 := registerNode_61_runs np w a d pl t h s1
  have h28 := registerNode_28_runs np (t + h) w a d pl 0 (s1 + h) 0
  rw [Nat.zero_add] at h28
  exact subExecNat_nodeSeqNorm h61 h28

private theorem registerNode_63_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_63 (ZF171.VM.registers np t w a d h 0 0 pl) .norm
      (ZF171.VM.registers np h (Cantor.pair t w) a d h 0 0 pl) := by
  have h59 := registerNode_59_runs np t w a d h pl
  have h62 := registerNode_62_runs np 0 (Cantor.pair t w) a d h 0 pl
  simp only [Nat.zero_add] at h62
  exact subExecNat_nodeSeqNorm h59 h62

private theorem registerNode_65_runs (np w a h pl : ℕ) (t d s1 : ℕ) :
    SubExecNat registerNode_65 (ZF171.VM.registers np t w a d h s1 0 pl) .norm
      (ZF171.VM.registers np (t + d) w a 0 h (s1 + d) 0 pl) := by
  induction d generalizing t s1 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨4, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_64 (ZF171.VM.registers np t w a (m + 1) h s1 0 pl) .norm
        (ZF171.VM.registers np t w a m h s1 0 pl) :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .depth ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hinc1 : SubExecNat registerNode_52 (ZF171.VM.registers np t w a m h s1 0 pl) .norm
        (ZF171.VM.registers np (t + 1) w a m h s1 0 pl) :=
      subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hinc6 : SubExecNat registerNode_21 (ZF171.VM.registers np (t + 1) w a m h s1 0 pl) (.cont 2)
        (ZF171.VM.registers np (t + 1) w a m h (s1 + 1) 0 pl) :=
      subExecNat_incContinue_eq (d := 2) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have ih' := ih (t + 1) (s1 + 1)
    rw [show t + 1 + m = t + (m + 1) by omega, show s1 + 1 + m = s1 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec (subExecNat_nodeSeqContEsc hinc1 hinc6) ih'

private theorem registerNode_67_runs (np t w a h s2 pl : ℕ) (d s1 : ℕ) :
    SubExecNat registerNode_67 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w a (d + s1) h 0 s2 pl) := by
  induction s1 generalizing d with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨6, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_1 (ZF171.VM.registers np t w a d h (m + 1) s2 pl) .norm
        (ZF171.VM.registers np t w a d h m s2 pl) :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hinc : SubExecNat registerNode_66 (ZF171.VM.registers np t w a d h m s2 pl) (.cont 1)
        (ZF171.VM.registers np t w a (d + 1) h m s2 pl) :=
      subExecNat_incContinue_eq (d := 1) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .depth ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have ih' := ih (d + 1); rw [show d + 1 + m = d + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem registerNode_69_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_69 (ZF171.VM.registers np t w a d h 0 0 pl) .norm
      (ZF171.VM.registers np d (Cantor.pair t w) a d h 0 0 pl) := by
  have h59 := registerNode_59_runs np t w a d h pl
  have h65 := registerNode_65_runs np (Cantor.pair t w) a h pl 0 d 0
  have h67 := registerNode_67_runs np d (Cantor.pair t w) a h 0 pl 0 d
  simp only [Nat.zero_add] at h65 h67
  exact subExecNat_nodeSeqNorm h59 (subExecNat_nodeSeqNorm h65 h67)

private theorem registerNode_71_runs (np w a d h s2 pl : ℕ) (t : ℕ) :
    SubExecNat registerNode_71 (ZF171.VM.registers np t w a d h 0 s2 pl) .norm
      (ZF171.VM.registers np (t + 4) w a d h 0 s2 pl) := by
  have hi1 : SubExecNat registerNode_52 (ZF171.VM.registers np t w a d h 0 s2 pl) .norm
      (ZF171.VM.registers np (t + 1) w a d h 0 s2 pl) :=
    subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _))
  have hi2 : SubExecNat registerNode_52 (ZF171.VM.registers np (t + 1) w a d h 0 s2 pl) .norm
      (ZF171.VM.registers np (t + 2) w a d h 0 s2 pl) :=
    subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _))
  have hi3 : SubExecNat registerNode_52 (ZF171.VM.registers np (t + 2) w a d h 0 s2 pl) .norm
      (ZF171.VM.registers np (t + 3) w a d h 0 s2 pl) :=
    subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _))
  have hi4 : SubExecNat registerNode_52 (ZF171.VM.registers np (t + 3) w a d h 0 s2 pl) .norm
      (ZF171.VM.registers np (t + 4) w a d h 0 s2 pl) :=
    subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _))
  exact subExecNat_nodeSeqNorm (subExecNat_nodeSeqNorm hi1 hi2) (subExecNat_nodeSeqNorm hi3 hi4)

private theorem registerNode_73_runs (np w a d h pl : ℕ) (m t : ℕ) :
    SubExecNat registerNode_73 (ZF171.VM.registers np t w a d h 0 m pl) (.contBrk 1)
      (ZF171.VM.registers np (t + 4 * (m + 1)) w a d h 0 0 pl) := by
  induction m generalizing t with
  | zero =>
    have h71 := registerNode_71_runs np w a d h 0 pl t
    exact subExecNat_nodeSeqContBrkEsc h71 (subExecNat_decCont1_zero ⟨7, by decide⟩ rfl)
  | succ m' ih =>
    have h71 := registerNode_71_runs np w a d h (m' + 1) pl t
    have hdec7 : SubExecNat registerNode_72 (ZF171.VM.registers np (t + 4) w a d h 0 (m' + 1) pl) (.cont 1)
        (ZF171.VM.registers np (t + 4) w a d h 0 m' pl) :=
      subExecNat_decCont1_succ_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₂ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have ih' := ih (t + 4)
    rw [show t + 4 + 4 * (m' + 1) = t + 4 * (m' + 1 + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop h71 hdec7 ih'

private theorem registerNode_75_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_75 (ZF171.VM.registers np t w a d h 0 0 pl) .norm
      (ZF171.VM.registers np (cI (Cantor.unpairLeft w) t) (Cantor.unpairRight w) a d h 0 0 pl) := by
  have h26 := registerNode_26_runs np t w a d h pl
  have h57 := registerNode_57_runs np (Cantor.unpairRight w) a d h pl t (Cantor.unpairLeft w) 0
  have h73 := registerNode_73_runs np (Cantor.unpairRight w) a d h pl (Cantor.pair t (Cantor.unpairLeft w)) 0
  simp only [Nat.zero_add] at h57 h73
  have hci : 4 * (Cantor.pair t (Cantor.unpairLeft w) + 1) = cI (Cantor.unpairLeft w) t := by unfold cI; omega
  rw [hci] at h73
  exact subExecNat_nodeSeqNorm h26 (subExecNat_nodeSeqContBrk1 h57 h73)

private theorem registerNode_79_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_79 (ZF171.VM.registers np t w a d h 0 0 pl) .norm
      (ZF171.VM.registers np t w a d (h + Cantor.unpairLeft pl) 0 0 (Cantor.unpairRight pl)) :=
  subExecNat_nodeSeqNorm (registerNode_45_runs np t w a d h pl)
    (registerNode_28_runs np t w a d (Cantor.unpairRight pl) h (Cantor.unpairLeft pl) 0)

private theorem registerNode_86_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_86 (ZF171.VM.registers np t w a d h 0 0 pl) .norm
      (ZF171.VM.registers np (cI t (d + Cantor.unpairLeft pl)) w a (d + Cantor.unpairLeft pl) h 0 0 (Cantor.unpairRight pl)) := by
  have h45 := registerNode_45_runs np t w a d h pl
  have h67 := registerNode_67_runs np t w a h 0 (Cantor.unpairRight pl) d (Cantor.unpairLeft pl)
  have h69 := registerNode_69_runs np t w a (d + Cantor.unpairLeft pl) h (Cantor.unpairRight pl)
  have h76 := registerNode_75_runs np (d + Cantor.unpairLeft pl) (Cantor.pair t w) a (d + Cantor.unpairLeft pl) h (Cantor.unpairRight pl)
  simp only [Cantor.unpairLeft_pair, Cantor.unpairRight_pair] at h76
  exact subExecNat_nodeSeqNorm (subExecNat_nodeSeqNorm h45 h67) (subExecNat_nodeSeqNorm h69 h76)

private theorem registerNode_81_runs (np w d h pl : ℕ) (t a s1 : ℕ) :
    SubExecNat registerNode_81 (ZF171.VM.registers np t w a d h s1 0 pl) .norm
      (ZF171.VM.registers np (t + a) w 0 d h (s1 + a) 0 pl) := by
  induction a generalizing t s1 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨3, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_50 (ZF171.VM.registers np t w (m + 1) d h s1 0 pl) .norm
        (ZF171.VM.registers np t w m d h s1 0 pl) :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .parameter ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hinc1 : SubExecNat registerNode_52 (ZF171.VM.registers np t w m d h s1 0 pl) .norm
        (ZF171.VM.registers np (t + 1) w m d h s1 0 pl) :=
      subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hinc6 : SubExecNat registerNode_21 (ZF171.VM.registers np (t + 1) w m d h s1 0 pl) (.cont 2)
        (ZF171.VM.registers np (t + 1) w m d h (s1 + 1) 0 pl) :=
      subExecNat_incContinue_eq (d := 2) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have ih' := ih (t + 1) (s1 + 1)
    rw [show t + 1 + m = t + (m + 1) by omega, show s1 + 1 + m = s1 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec (subExecNat_nodeSeqContEsc hinc1 hinc6) ih'

private theorem registerNode_83_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_83 (ZF171.VM.registers np t w a d h 0 0 pl) .norm
      (ZF171.VM.registers np a (Cantor.pair t w) a d h 0 0 pl) := by
  have h59 := registerNode_59_runs np t w a d h pl
  have h82 := registerNode_81_runs np (Cantor.pair t w) d h pl 0 a 0
  have h47 := registerNode_47_runs np a (Cantor.pair t w) d h 0 pl 0 a
  simp only [Nat.zero_add] at h82 h47
  exact subExecNat_nodeSeqNorm h59 (subExecNat_nodeSeqNorm h82 h47)

private theorem registerNode_141_runs (np t w d h pl : ℕ) (a s1 s2 : ℕ) :
    SubExecNat registerNode_141 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w 0 d h (s1 + a) (s2 + a) pl) := by
  induction a generalizing s1 s2 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨3, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_50 (ZF171.VM.registers np t w (m + 1) d h s1 s2 pl) .norm
        (ZF171.VM.registers np t w m d h s1 s2 pl) :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .parameter ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hinc7 : SubExecNat registerNode_139 (ZF171.VM.registers np t w m d h s1 s2 pl) .norm
        (ZF171.VM.registers np t w m d h s1 (s2 + 1) pl) :=
      subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₂ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hinc6 : SubExecNat registerNode_21 (ZF171.VM.registers np t w m d h s1 (s2 + 1) pl) (.cont 2)
        (ZF171.VM.registers np t w m d h (s1 + 1) (s2 + 1) pl) :=
      subExecNat_incContinue_eq (d := 2) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have ih' := ih (s1 + 1) (s2 + 1)
    rw [show s1 + 1 + m = s1 + (m + 1) by omega, show s2 + 1 + m = s2 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec (subExecNat_nodeSeqContEsc hinc7 hinc6) ih'

private theorem registerNode_144_runs (np t w a d h s1 s2 pl : ℕ) :
    SubExecNat registerNode_144 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np (if h = s1 then 0 else t) w a d 0 0 s2 pl) := by
  by_cases heq : h = s1
  · rw [ite_eq_left heq]
    have h11 := (registerNode_11_runs np t w a d h s1 s2 pl).1 heq
    have hclr : SubExecNat registerNode_143 (ZF171.VM.registers np t w a d 0 0 s2 pl) .norm
        (ZF171.VM.registers np 0 w a d 0 0 s2 pl) :=
      subExecNat_clrDec_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _))
    exact subExecNat_nodeSeqNorm h11 hclr
  · rw [ite_eq_right heq]
    exact subExecNat_nodeLeftBrk1 ((registerNode_11_runs np t w a d h s1 s2 pl).2 heq)

private theorem registerNode_146_runs (np t w a s1 s2 pl : ℕ) (h d : ℕ) :
    SubExecNat registerNode_146 (ZF171.VM.registers np t w a d h s1 s2 pl) .norm
      (ZF171.VM.registers np t w a 0 (h + d) s1 s2 pl) := by
  induction d generalizing h with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨4, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_64 (ZF171.VM.registers np t w a (m + 1) h s1 s2 pl) .norm
        (ZF171.VM.registers np t w a m h s1 s2 pl) :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .depth ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hinc : SubExecNat registerNode_27 (ZF171.VM.registers np t w a m h s1 s2 pl) (.cont 1)
        (ZF171.VM.registers np t w a m (h + 1) s1 s2 pl) :=
      subExecNat_incContinue_eq (d := 1) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .hypothesis ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have ih' := ih (h + 1); rw [show h + 1 + m = h + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem registerNode_148_runs (np t w d h a pl : ℕ) :
    SubExecNat registerNode_148 (ZF171.VM.registers np t w 0 d h a a pl)
      (if a = d then .norm else .brk 1)
      (ZF171.VM.registers np (if a = h then 0 else t) w 0 0 0 0 0 pl) := by
  have h141a := registerNode_144_runs np t w 0 d h a a pl
  have h19 := registerNode_19_runs np (if h = a then 0 else t) w 0 d 0 pl 0 a
  have h143 := registerNode_146_runs np (if h = a then 0 else t) w 0 a 0 pl 0 d
  simp only [Nat.zero_add] at h19 h143
  have h141 : SubExecNat registerNode_145 (ZF171.VM.registers np t w 0 d h a a pl) .norm
      (ZF171.VM.registers np (if h = a then 0 else t) w 0 d 0 a 0 pl) :=
    subExecNat_nodeSeqNorm h141a h19
  have hha : (if h = a then 0 else t) = (if a = h then 0 else t) := by
    by_cases hh : a = h <;> simp [hh, Ne.symm]
  rw [hha] at h141 h143
  have h11 := registerNode_11_runs np (if a = h then 0 else t) w 0 0 d a 0 pl
  by_cases had : a = d
  · rw [ite_eq_left had]
    exact subExecNat_nodeSeqNorm h141 (subExecNat_nodeSeqNorm h143 (h11.1 had.symm))
  · rw [ite_eq_right had]
    exact subExecNat_nodeSeqBrk (by decide) h141
      (subExecNat_nodeSeqBrk (by decide) h143 (h11.2 (Ne.symm had)))

/-! ## 4. Constructive Reflection for `registerNode_167` (`233 AxAtoms`, `decide +kernel`) -/

open ZF171.Enumeration ZF171.Enumeration.AxiomTokens OpenTuring.Calculus.CGB2.AxiomProgram

private def axiomRegisters (s : (AxState Nat)) : Fin registerCount → ℕ :=
  ZF171.VM.registers s.np s.t ((List.foldr Cantor.pair) s.w0 s.stk) s.a s.d s.h s.s1 s.s2 s.pl

private theorem axiomStep_runs (a : AxAtom) (s s' : (AxState Nat))
    (h : (stepNormal natAxOps) s a = some s') :
    match a with
    | .inc1 => SubExecNat registerNode_52 (axiomRegisters s) .norm (axiomRegisters s')
    | .p0 => SubExecNat registerNode_59 (axiomRegisters s) .norm (axiomRegisters s')
    | .ph => SubExecNat registerNode_63 (axiomRegisters s) .norm (axiomRegisters s')
    | .pd => SubExecNat registerNode_69 (axiomRegisters s) .norm (axiomRegisters s')
    | .pa => SubExecNat registerNode_83 (axiomRegisters s) .norm (axiomRegisters s')
    | .opI => SubExecNat registerNode_75 (axiomRegisters s) .norm (axiomRegisters s')
    | .unpH => SubExecNat registerNode_79 (axiomRegisters s) .norm (axiomRegisters s')
    | .a7Head => SubExecNat registerNode_86 (axiomRegisters s) .norm (axiomRegisters s')
    | .aToT => SubExecNat registerNode_141 (axiomRegisters s) .norm (axiomRegisters s')
    | .gate => True := by
  cases a
  · simp only [stepNormal, Option.some.injEq] at h; subst h
    dsimp only [axiomRegisters]
    exact subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _))
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_59_runs np t ((List.foldr Cantor.pair) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_63_runs np t ((List.foldr Cantor.pair) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_69_runs np t ((List.foldr Cantor.pair) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_83_runs np t ((List.foldr Cantor.pair) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    cases stk with
    | nil => cases h
    | cons top rest =>
      simp only [Option.some.injEq] at h; subst h
      simpa only [axiomRegisters, List.foldr_cons, List.foldr_nil, Cantor.unpairLeft_pair, Cantor.unpairRight_pair] using
        registerNode_75_runs np t (Cantor.pair top ((List.foldr Cantor.pair) w0 rest)) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_79_runs np t ((List.foldr Cantor.pair) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_86_runs np t ((List.foldr Cantor.pair) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    by_cases hss : s1 = 0 ∧ s2 = 0
    · rcases hss with ⟨rfl, rfl⟩
      have h' : some (⟨np, t, stk, w0, 0, d, h0, a0, a0, pl⟩ : (AxState Nat)) = some s' := h
      injection h' with hs; subst hs
      simpa only [axiomRegisters, Nat.zero_add] using
        registerNode_141_runs np t ((List.foldr Cantor.pair) w0 stk) d h0 pl a0 0 0
    · have h' : (if s1 = 0 ∧ s2 = 0 then some (⟨np, t, stk, w0, 0, d, h0, a0, a0, pl⟩ : (AxState Nat))
          else none) = some s' := h
      rw [ite_eq_right hss] at h'; cases h'
  · cases h

private theorem parseAxAtoms_soundNat (t : ProgramTree registerCount) :
    ∀ (xs : List AxAtom) (s s' : (AxState Nat)) (ex : ProgramTree.Exit),
      parseAxAtoms t = some xs → (execute natAxOps) xs s = some (ex, s') →
      SubExecNat t (axiomRegisters s) ex (axiomRegisters s') := by
  intro xs s s' ex parsed ran
  exact parse_sound natAxOps atomTree (fun t x e y => SubExecNat t (axiomRegisters x) e (axiomRegisters y))
    (fun {atom x y} live step => by
      cases atom <;> first | contradiction | exact axiomStep_runs _ x y step)
    (fun {initial next exit} gate => by
      rcases initial with ⟨np, t0, stk, w0, sa, d, h0, s1, s2, pl⟩
      simp only [execute] at gate
      by_cases hok : sa = 0 ∧ s1 = s2
      · rw [ite_eq_left hok] at gate
        rcases hok with ⟨rfl, hs⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at gate
        rcases gate with ⟨rfl, rfl⟩
        subst hs
        exact registerNode_148_runs np t0 ((List.foldr Cantor.pair) w0 stk) d h0 s1 pl
      · rw [ite_eq_right hok] at gate; cases gate)
    subExecNat_nodeSeqNorm (subExecNat_nodeSeqBrk (by decide : 0 < 1)) parsed ran

private theorem registerNode_164_runs (np t w a d h pl : ℕ) :
    let p1 := Cantor.unpair pl
    let p2 := Cantor.unpair p1.2
    let d2 := d + p2.1
    let h2 := h + p1.1
    let mem' := ((stepCommand nativeOperations ⟨[]⟩) (.ax a p2.1 p1.1) ⟨t, w, d, h⟩).getD ⟨0, 0, 0, 0⟩
    SubExecNat registerNode_164 (ZF171.VM.registers np t w a d h 0 0 pl)
      (if a = d2 then .norm else .brk 1)
      (ZF171.VM.registers np (if a = h2 then 0 else cAxG a d2 h2) mem'.w 0 0 0 0 0 p2.2) := by
  have hd := parseAxAtoms_soundNat registerNode_164 axTokensGate _ _ _
    parseAxAtoms_registerNode_164 (execute_ax_word np t w a d h pl)
  exact hd

private theorem registerNode_168_runs (np t w d h pl : ℕ) :
    let p := Cantor.unpair pl
    let mem' := ((stepCommand nativeOperations ⟨[]⟩) (.mp p.1) ⟨t, w, d, h⟩).getD ⟨0, 0, 0, 0⟩
    SubExecNat registerNode_168 (ZF171.VM.registers np t w 0 d h 0 0 pl) .norm
      (ZF171.VM.registers np mem'.t mem'.w 0 mem'.d mem'.h 0 0 p.2) := by
  intro p mem'
  have h93 := registerNode_86_runs np t w 0 d h pl
  have h53 := registerNode_54_runs np w 0 (d + Cantor.unpairLeft pl) h 0 (Cantor.unpairRight pl) (cI t (d + Cantor.unpairLeft pl)) 0
  rw [Nat.zero_add] at h53
  have h11 := registerNode_11_runs np 0 w 0 (d + Cantor.unpairLeft pl) h (cI t (d + Cantor.unpairLeft pl)) 0 (Cantor.unpairRight pl)
  by_cases heq : h = cI t (d + Cantor.unpairLeft pl)
  · have h178 : SubExecNat registerNode_168 (ZF171.VM.registers np t w 0 d h 0 0 pl) .norm
        (ZF171.VM.registers np (d + Cantor.unpairLeft pl) (Cantor.pair 0 w) 0 (d + Cantor.unpairLeft pl) 0 0 0 (Cantor.unpairRight pl)) :=
      subExecNat_nodeSeqNorm h93 (subExecNat_nodeSeqNorm h53
        (subExecNat_nodeSeqNorm (h11.1 heq) (registerNode_69_runs np 0 w 0 (d + Cantor.unpairLeft pl) 0 (Cantor.unpairRight pl))))
    have hm : mem' = ⟨d + Cantor.unpairLeft pl, Cantor.pair 0 w, d + Cantor.unpairLeft pl, 0⟩ :=
      congrArg (fun o : Option (Memory Nat) => o.getD ⟨0, 0, 0, 0⟩)
        (step_mp_of_match (m := ⟨t, w, d, h⟩) heq)
    rw [hm]; exact h178
  · have h178 : SubExecNat registerNode_168 (ZF171.VM.registers np t w 0 d h 0 0 pl) .norm
        (ZF171.VM.registers np 0 w 0 (d + Cantor.unpairLeft pl) 0 0 0 (Cantor.unpairRight pl)) :=
      subExecNat_nodeSeqNorm h93 (subExecNat_nodeSeqNorm h53
        (subExecNat_nodeLeftBrk1 (h11.2 heq)))
    have hm : mem' = ⟨0, w, d + Cantor.unpairLeft pl, 0⟩ :=
      congrArg (fun o : Option (Memory Nat) => o.getD ⟨0, 0, 0, 0⟩)
        (step_mp_of_mismatch (m := ⟨t, w, d, h⟩) heq)
    rw [hm]; exact h178

private theorem registerNode_173_runs (np t w d h pl : ℕ) :
    SubExecNat registerNode_173 (ZF171.VM.registers np t w 0 d h 0 0 pl) .norm
      (ZF171.VM.registers np h w 0 d (t + h) 0 0 pl) := by
  have h53 := registerNode_54_runs np w 0 d h 0 pl t 0
  have h69 := registerNode_62_runs np 0 w 0 d h t pl
  rw [Nat.zero_add] at h53 h69
  exact subExecNat_nodeSeqNorm h53 h69

/-! ## 5. Single-Step Simulation (`((stepEnumerator nativeOperations) ⟨[]⟩)` ↔ `registerDAG.programWithFallback id (fun _ => .halt)`) & Main Theorem -/

def storeToRegs (st : (EnumeratorState Nat)) : Fin registerCount → ℕ :=
  ZF171.VM.registers st.np st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0 st.pl

private theorem cEnumStep_sim_recordProgNat (st : (EnumeratorState Nat)) :
    match ((stepEnumerator nativeOperations) ⟨[]⟩) st with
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
      some ⟨2618, by decide⟩ := by decide +kernel
  have htgt_181_cont : ProgramTree.exitTarget registerDAG [true, false, true, false] (.cont 1) =
      some ⟨21, by decide⟩ := by decide +kernel
  have hsub_182 : ProgramTree.subtree registerDAG [true, false, true, true] = some registerNode_173 := rfl
  have hloc_182 : registerDAG.locate [true, false, true, true] 0 = some 2618 := rfl
  have htgt_182_norm : ProgramTree.exitTarget registerDAG [true, false, true, true] .norm =
      some ⟨2625, by decide⟩ := by decide +kernel
  have hsub_36 : ProgramTree.subtree registerDAG [true, true] = some registerNode_21 := rfl
  have hloc_36 : registerDAG.locate [true, true] 0 = some 2625 := rfl
  have htgt_36_cont : ProgramTree.exitTarget registerDAG [true, true] (.cont 2) =
      some ⟨0, by decide⟩ := by decide +kernel
  set code := if st.pl = 0 then Cantor.pair 0 st.np else st.pl - 1
  set np' := if st.pl = 0 then st.np + 1 else st.np
  have hr50 := registerNode_49_runs st.np st.mem.t st.mem.w st.mem.d st.mem.h st.pl
    [true, false, false] ⟨21, by decide⟩ hsub_50 hloc_50 ⟨38, by decide⟩ htgt_50
  cases htag : Cantor.unpairLeft code with
  | zero =>
    rw [htag] at hr50
    have h181 := subExecNat_nodeLeftBrk1 (r := registerNode_171) (n := 2580)
      (subExecNat_decZero (regs := ZF171.VM.registers np' st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0
        (Cantor.unpairRight code))
        ⟨3, by decide⟩ rfl)
      [true, false, true, false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨2618, by decide⟩ htgt_181_norm
    have h182 := registerNode_173_runs np' st.mem.t st.mem.w st.mem.d st.mem.h (Cantor.unpairRight code)
      [true, false, true, true] ⟨2618, by decide⟩ hsub_182 hloc_182 ⟨2625, by decide⟩ htgt_182_norm
    have h36_sub : SubExecNat registerNode_21
        (ZF171.VM.registers np' st.mem.h st.mem.w 0 st.mem.d (st.mem.t + st.mem.h) 0 0 (Cantor.unpairRight code)) (.cont 2)
        (ZF171.VM.registers np' st.mem.h st.mem.w 0 st.mem.d (st.mem.t + st.mem.h) 1 0 (Cantor.unpairRight code)) := by
      exact subExecNat_incContinue_eq (d := 2) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have h36 := h36_sub [true, true] ⟨2625, by decide⟩ hsub_36 hloc_36 ⟨0, by decide⟩ htgt_36_cont
    have hra3 := rmReachesPos_trans (rmReachesPos_trans (rmReachesPos_trans hr50 h181) h182) h36
    have h31 := registerNode_30_runs np' st.mem.h st.mem.w 0 st.mem.d (st.mem.t + st.mem.h) 1 (Cantor.unpairRight code)
    by_cases hsum : st.mem.t + st.mem.h = 1
    · have hc : ((stepEnumerator nativeOperations) ⟨[]⟩) st = none :=
        ((enumStep_decode_nonAx ⟨[]⟩) st _ _ (decode_shift htag) (fun _ _ _ h => by cases h)).trans
          (congrArg (Option.map _) (show (stepCommand nativeOperations ⟨[]⟩) .shift st.mem = none from ite_eq_left hsum))
      rw [hc]
      exact rmHalts_of_reachesPos hra3 (h31.1 hsum [false] ⟨0, by decide⟩ hsub_31 hloc_31)
    · have hc : ((stepEnumerator nativeOperations) ⟨[]⟩) st = some ⟨np', Cantor.unpairRight code, ⟨st.mem.h, Cantor.unpairRight st.mem.w, st.mem.d,
        Cantor.unpairLeft st.mem.w⟩⟩ :=
        ((enumStep_decode_nonAx ⟨[]⟩) st _ _ (decode_shift htag) (fun _ _ _ h => by cases h)).trans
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
          (ZF171.VM.registers np' st.mem.t st.mem.w 1 st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) .norm
          (ZF171.VM.registers np' st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) := by
        exact subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .parameter ⟨_, _, _, _, _, _, _, _, _⟩ _))
      have h173 : SubExecNat registerNode_165
          (ZF171.VM.registers np' st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) .norm
          (ZF171.VM.registers np' st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) :=
        subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨3, by decide⟩ rfl)
      set mem_mp := ((stepCommand nativeOperations ⟨[]⟩) (.mp (Cantor.unpairLeft (Cantor.unpairRight code))) st.mem).getD ⟨0, 0, 0, 0⟩
      have h178 := registerNode_168_runs np' st.mem.t st.mem.w st.mem.d st.mem.h (Cantor.unpairRight code)
      have h181 : SubExecNat registerNode_172
          (ZF171.VM.registers np' st.mem.t st.mem.w 1 st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) (.cont 1)
          (ZF171.VM.registers np' mem_mp.t mem_mp.w 0 mem_mp.d mem_mp.h 0 0 (Cantor.unpairRight (Cantor.unpairRight code))) :=
        subExecNat_nodeSeqContEsc hdec3a
          (subExecNat_nodeSeqContEsc (subExecNat_nodeSeqNorm h173 h178) (subExecNat_continueTo 3 _))
      have hr181 := h181 [true, false, true,
        false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont
      have hmp : ((stepEnumerator nativeOperations) ⟨[]⟩) st = some ⟨np', Cantor.unpairRight (Cantor.unpairRight code), mem_mp⟩ :=
        ((enumStep_decode_nonAx ⟨[]⟩) st _ _ (decode_mp htag) (fun _ _ _ h => by cases h)).trans
          (congrArg (Option.map _) (step_mp_eq_some (Cantor.unpairLeft (Cantor.unpairRight code)) st.mem ⟨0, 0, 0, 0⟩))
      rw [hmp]
      exact rmReachesPos_trans hr50 hr181
    | succ a =>
      rw [htag] at hr50
      have hdec3a : SubExecNat registerNode_50
          (ZF171.VM.registers np' st.mem.t st.mem.w (a + 2) st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) .norm
          (ZF171.VM.registers np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) := by
        exact subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .parameter ⟨_, _, _, _, _, _, _, _, _⟩ _))
      have hdec3b : SubExecNat registerNode_50
          (ZF171.VM.registers np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) .norm
          (ZF171.VM.registers np' st.mem.t st.mem.w a st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) := by
        exact subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .parameter ⟨_, _, _, _, _, _, _, _, _⟩ _))
      set mem_ax := ((stepCommand nativeOperations ⟨[]⟩) (.ax a (Cantor.unpairLeft (Cantor.unpairRight (Cantor.unpairRight code))) (Cantor.unpairLeft (Cantor.unpairRight code))) st.mem).getD ⟨0,
        0, 0, 0⟩
      set rest := Cantor.unpairRight (Cantor.unpairRight (Cantor.unpairRight code))
      have h174 := registerNode_164_runs np' st.mem.t st.mem.w a st.mem.d st.mem.h (Cantor.unpairRight code)
      have hax_gen :=
        (enumStep_decode_ax ⟨[]⟩) st a (Cantor.unpairLeft (Cantor.unpairRight (Cantor.unpairRight code))) (Cantor.unpairLeft (Cantor.unpairRight code)) rest
        (decode_ax htag)
      by_cases had : a = st.mem.d + Cantor.unpairLeft (Cantor.unpairRight (Cantor.unpairRight code))
      · have h174' : SubExecNat registerNode_164
            (ZF171.VM.registers np' st.mem.t st.mem.w a st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) .norm
            (ZF171.VM.registers np' (if a = st.mem.h + Cantor.unpairLeft (Cantor.unpairRight code) then 0
              else cAxG a (st.mem.d + Cantor.unpairLeft (Cantor.unpairRight (Cantor.unpairRight code))) (st.mem.h + Cantor.unpairLeft (Cantor.unpairRight code)))
              mem_ax.w 0 0 0 0 0 rest) := by
          have hex : (if a = st.mem.d + Cantor.unpairLeft (Cantor.unpairRight (Cantor.unpairRight code)) then (ProgramTree.Exit.norm : ProgramTree.Exit)
              else .brk 1) = .norm := ite_eq_left had
          rw [← hex]; exact h174
        have h165 : SubExecNat registerNode_165
            (ZF171.VM.registers np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) .norm
            (ZF171.VM.registers np' (if a = st.mem.h + Cantor.unpairLeft (Cantor.unpairRight code) then 0
              else cAxG a (st.mem.d + Cantor.unpairLeft (Cantor.unpairRight (Cantor.unpairRight code))) (st.mem.h + Cantor.unpairLeft (Cantor.unpairRight code)))
              mem_ax.w 0 0 0 0 0 rest) :=
          subExecNat_nodeSeqNorm hdec3b h174'
        set t_mid := if a = st.mem.h + Cantor.unpairLeft (Cantor.unpairRight code) then 0
          else cAxG a (st.mem.d + Cantor.unpairLeft (Cantor.unpairRight (Cantor.unpairRight code))) (st.mem.h + Cantor.unpairLeft (Cantor.unpairRight code))
        have hmp_ne : ∀ v : ℕ, (0 : ℕ) ≠ cI t_mid v := by intro v; unfold cI; omega
        have h168_raw := registerNode_168_runs np' t_mid mem_ax.w 0 0 rest
        have h168 : SubExecNat registerNode_168
            (ZF171.VM.registers np' t_mid mem_ax.w 0 0 0 0 0 rest) .norm
            (ZF171.VM.registers np' 0 mem_ax.w 0 (Cantor.unpairLeft rest) 0 0 0 (Cantor.unpairRight rest)) := by
          simpa [stepCommand, shiftMemory, axOutput, hmp_ne, Cantor.unpair, Cantor.unpairLeft, Cantor.unpairRight] using h168_raw
        have h179 : SubExecNat registerNode_169
            (ZF171.VM.registers np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) .norm
            (ZF171.VM.registers np' 0 mem_ax.w 0 (Cantor.unpairLeft rest) 0 0 0 (Cantor.unpairRight rest)) :=
          subExecNat_nodeSeqNorm h165 h168
        have h181 : SubExecNat registerNode_172
            (ZF171.VM.registers np' st.mem.t st.mem.w (a + 2) st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) (.cont 1)
            (ZF171.VM.registers np' 0 mem_ax.w 0 (Cantor.unpairLeft rest) 0 0 0 (Cantor.unpairRight rest)) :=
          subExecNat_nodeSeqContEsc hdec3a
            (subExecNat_nodeSeqContEsc h179 (subExecNat_continueTo 3 _))
        have hr181 := h181 [true, false, true,
          false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont
        have hax : ((stepEnumerator nativeOperations) ⟨[]⟩) st = some ⟨np', Cantor.unpairRight rest, ⟨0, mem_ax.w, Cantor.unpairLeft rest, 0⟩⟩ := by
          simpa [had, np', mem_ax] using hax_gen
        rw [hax]
        exact rmReachesPos_trans hr50 hr181
      · have ht_eq : (if a = st.mem.h + Cantor.unpairLeft (Cantor.unpairRight code) then 0
            else cAxG a (st.mem.d + Cantor.unpairLeft (Cantor.unpairRight (Cantor.unpairRight code))) (st.mem.h + Cantor.unpairLeft (Cantor.unpairRight code))) =
              mem_ax.t := by
          dsimp only [mem_ax, stepCommand, shiftMemory, axOutput, Option.getD_some]
          by_cases hah : a = st.mem.h + Cantor.unpairLeft (Cantor.unpairRight code) <;> simp [had, hah]
        have hmd : mem_ax.d = 0 := rfl
        have hmh : mem_ax.h = 0 := rfl
        have h174' : SubExecNat registerNode_164
            (ZF171.VM.registers np' st.mem.t st.mem.w a st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) (.brk 1)
            (ZF171.VM.registers np' mem_ax.t mem_ax.w 0 mem_ax.d mem_ax.h 0 0 rest) := by
          have hex : (if a = st.mem.d + Cantor.unpairLeft (Cantor.unpairRight (Cantor.unpairRight code)) then (ProgramTree.Exit.norm : ProgramTree.Exit)
              else .brk 1) = .brk 1 := ite_eq_right had
          rw [← ht_eq, hmd, hmh, ← hex]; exact h174
        have h179 : SubExecNat registerNode_169
            (ZF171.VM.registers np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) .norm
            (ZF171.VM.registers np' mem_ax.t mem_ax.w 0 mem_ax.d mem_ax.h 0 0 rest) :=
          subExecNat_nodeLeftBrk1 (subExecNat_nodeSeqBrk (by decide) hdec3b h174')
        have h181 : SubExecNat registerNode_172
            (ZF171.VM.registers np' st.mem.t st.mem.w (a + 2) st.mem.d st.mem.h 0 0 (Cantor.unpairRight code)) (.cont 1)
            (ZF171.VM.registers np' mem_ax.t mem_ax.w 0 mem_ax.d mem_ax.h 0 0 rest) :=
          subExecNat_nodeSeqContEsc hdec3a
            (subExecNat_nodeSeqContEsc h179 (subExecNat_continueTo 3 _))
        have hr181 := h181 [true, false, true,
          false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont
        have hax : ((stepEnumerator nativeOperations) ⟨[]⟩) st = some ⟨np', rest, mem_ax⟩ := by
          simpa [had, np', mem_ax] using hax_gen
        rw [hax]
        exact rmReachesPos_trans hr50 hr181

private def enumeratorFrame (st : (EnumeratorState Nat)) : RegisterMachine.State (Fin registerCount) (Fin registerDAG.size) :=
  ⟨⟨21, by decide⟩, storeToRegs st⟩

private theorem enumeratorSimulation : OpenTuring.Machine.Simulation.SegmentSimulation
    ((stepEnumerator nativeOperations) ⟨[]⟩) (RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt))) (fun st s => s = enumeratorFrame st) where
  halt := by
    rintro st _ rfl stopped
    simpa only [stopped, enumeratorFrame] using cEnumStep_sim_recordProgNat st
  advance := by
    rintro st st' _ rfl edge
    have segment := cEnumStep_sim_recordProgNat st
    rw [edge] at segment
    obtain ⟨k, positive, run⟩ := segment
    exact ⟨k, enumeratorFrame st', positive, run, rfl⟩

/-- Register-machine semantics from any enumerator store, including the canonical store. -/
theorem logicalHalts_iff_enumerator (st : (EnumeratorState Nat)) :
    OpenTuring.PartialRun.Halts (RegisterMachine.step nativeLogicalRegisterProgram)
      ⟨(⟨21, by decide⟩ : Fin registerDAG.size).cast registerDAG_size, storeToRegs st⟩ ↔
      OpenTuring.Machine.Simulation.Terminates ((stepEnumerator nativeOperations) ⟨[]⟩) st :=
  (enumeratorSimulation.halts_iff (s := st) rfl).trans
    (OpenTuring.Machine.Simulation.Terminates.iff_halts _ _).symm

end ZF171.Enumeration
