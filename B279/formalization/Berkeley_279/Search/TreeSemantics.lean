/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Berkeley_279.Search.TreeResolution
public import Berkeley_279.Search.RegisterPlacement
public import OpenTuring.RegisterMachine.Tree.Execution
public import OpenTuring.Machine.Simulation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.SplitIfs

/-! Positive execution of primitive instructions and structured tree exits. -/

@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Berkeley_279.Search
open OpenTuring.Calculus.CGB2
open TreeData OpenTuring
open OpenTuring.RegisterMachine (ProgramTree DAGPrim)

attribute [-simp] Nat.add_eq_left Nat.left_eq_add Nat.add_eq_right Nat.right_eq_add

/-! ## Register states and positive reachability -/

def RMReachesPos (s₁ s₂ : RegisterMachine.State (Fin registerCount) (Fin registerDAG.size)) : Prop :=
  ∃ k : ℕ, 0 < k ∧ OpenTuring.PartialRun.advance (OpenTuring.RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt))) s₁ k = some s₂

theorem rmReachesPos_step {s₁ s₂ : RegisterMachine.State (Fin registerCount) (Fin registerDAG.size)}
    (h : RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt)) s₁ = some s₂) : RMReachesPos s₁ s₂ :=
  ⟨1, Nat.zero_lt_one, by rw [PartialRun.advance_succ_left, h]; rfl⟩

theorem rmReachesPos_trans {s₁ s₂ s₃ : RegisterMachine.State (Fin registerCount) (Fin registerDAG.size)}
    (h1 : RMReachesPos s₁ s₂) (h2 : RMReachesPos s₂ s₃) : RMReachesPos s₁ s₃ := by
  rcases h1 with ⟨k₁, hk₁, hr1⟩
  rcases h2 with ⟨k₂, hk₂, hr2⟩
  exact ⟨k₁ + k₂, by omega, PartialRun.advance_join hr1 hr2⟩

theorem rmHalts_of_reachesPos {s₁ s₂ : RegisterMachine.State (Fin registerCount) (Fin registerDAG.size)}
    (h1 : RMReachesPos s₁ s₂) (h2 : OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt))) s₂) :
    OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt))) s₁ := by
  rcases h1 with ⟨k, _, hr⟩
  obtain ⟨m, finish, ran, stop⟩ := h2
  exact ⟨k + m, finish, PartialRun.advance_join hr ran, stop⟩

/-! ## Primitive instructions and structured exits -/

def SubExecNat (u : ProgramTree registerCount) (regs₀ : Fin registerCount → ℕ)
    (ex : ProgramTree.Exit) (regs₁ : Fin registerCount → ℕ) : Prop :=
  ∀ (pref : List Bool) (k₀ : Fin registerDAG.size),
    ProgramTree.subtree registerDAG pref = some u →
    registerDAG.locate pref 0 = some k₀.val →
    match ex with
    | .halt => OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt))) ⟨k₀, regs₀⟩
    | _ => ∀ tgt : Fin registerDAG.size,
        ProgramTree.exitTarget registerDAG pref ex = some tgt →
        RMReachesPos ⟨k₀, regs₀⟩ ⟨tgt, regs₁⟩

theorem subExecNat_inc (r : Fin registerCount) (regs : Fin registerCount → ℕ) :
    SubExecNat (.leaf (.inc r)) regs .norm (OpenTuring.Store.set regs r (regs r + 1)) := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : registerDAG.programWithFallback id (fun _ => .halt) k₀ = .inc r tgt :=
    ProgramTree.program_inc_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub htgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, hprog])

theorem subExecNat_decZero (r : Fin registerCount) {regs : Fin registerCount → ℕ}
    (hz : regs r = 0) : SubExecNat (.leaf (.dec r)) regs (.brk 1) regs := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    ProgramTree.program_dec_of_leaf (mapReg := id) (fallback := fun _ => .halt)
      registerDAG_wellFormed hloc registerDAG_depths hsub
  have destination := Option.some.inj (atZero.symm.trans htgt)
  subst tgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, instruction, hz])

theorem subExecNat_decSucc {r : Fin registerCount} {regs : Fin registerCount → ℕ} {v : ℕ}
    (hsucc : regs r = v + 1) : SubExecNat (.leaf (.dec r)) regs .norm (OpenTuring.Store.set regs r v) := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    ProgramTree.program_dec_of_leaf (mapReg := id) (fallback := fun _ => .halt)
      registerDAG_wellFormed hloc registerDAG_depths hsub
  have destination := Option.some.inj (atPositive.symm.trans htgt)
  subst tgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, instruction, hsucc])

theorem subExecNat_clrDec (r : Fin registerCount) (regs : Fin registerCount → ℕ) :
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

theorem subExecNat_breakTo (d : ℕ) (regs : Fin registerCount → ℕ) :
    SubExecNat (.leaf (.breakTo d)) regs (.brk d) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : registerDAG.programWithFallback id (fun _ => .halt) k₀ = .jmp tgt :=
    ProgramTree.program_breakTo_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub htgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, hprog])

theorem subExecNat_continueTo (d : ℕ) (regs : Fin registerCount → ℕ) :
    SubExecNat (.leaf (.continueTo d)) regs (.cont d) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : registerDAG.programWithFallback id (fun _ => .halt) k₀ = .jmp tgt :=
    ProgramTree.program_continueTo_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub htgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, hprog])

theorem subExecNat_incContinue (r : Fin registerCount) (d : ℕ) (regs : Fin registerCount →
    ℕ) :
    SubExecNat (.leaf (.incContinue r d)) regs (.cont d) (OpenTuring.Store.set regs r (regs r + 1)) := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : registerDAG.programWithFallback id (fun _ => .halt) k₀ = .inc r tgt :=
    ProgramTree.program_incContinue_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub htgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, hprog])

theorem subExecNat_halt (regs : Fin registerCount → ℕ) :
    SubExecNat (.leaf .halt) regs .halt regs := by
  intro pref k₀ hsub hloc
  have hprog : registerDAG.programWithFallback id (fun _ => .halt) k₀ = .halt :=
    ProgramTree.program_halt_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub
  exact ⟨0, _, rfl, by simp [RegisterMachine.step, hprog]⟩

theorem subExecNat_inc_eq {r : Fin registerCount} {regs regs₁ : Fin registerCount → ℕ}
    (hupd : OpenTuring.Store.set regs r (regs r + 1) = regs₁) :
    SubExecNat (.leaf (.inc r)) regs .norm regs₁ :=
  hupd ▸ subExecNat_inc r regs

theorem subExecNat_decSucc_eq {r : Fin registerCount} {regs regs₁ : Fin registerCount →
    ℕ} {v : ℕ}
    (hsucc : regs r = v + 1) (hupd : OpenTuring.Store.set regs r v = regs₁) :
    SubExecNat (.leaf (.dec r)) regs .norm regs₁ :=
  hupd ▸ subExecNat_decSucc hsucc

theorem subExecNat_incContinue_eq {r : Fin registerCount} {d : ℕ}
    {regs regs₁ : Fin registerCount → ℕ}
    (hupd : OpenTuring.Store.set regs r (regs r + 1) = regs₁) :
    SubExecNat (.leaf (.incContinue r d)) regs (.cont d) regs₁ :=
  hupd ▸ subExecNat_incContinue r d regs

theorem subExecNat_clrDec_eq {r : Fin registerCount} {regs regs₁ : Fin registerCount → ℕ}
    (hupd : OpenTuring.Store.set regs r 0 = regs₁) :
    SubExecNat (.leaf (.clrDec r)) regs .norm regs₁ :=
  hupd ▸ subExecNat_clrDec r regs

abbrev natSubtreeReach (a : Fin registerDAG.size) (x : Fin registerCount → Nat)
    (b : Fin registerDAG.size) (y : Fin registerCount → Nat) : Prop :=
  RMReachesPos ⟨a, x⟩ ⟨b, y⟩

abbrev natSubtreeHalt (pc : Fin registerDAG.size) (regs : Fin registerCount → Nat) : Prop :=
  OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt))) ⟨pc, regs⟩

theorem subExecNat_nodeLeftHalt {n : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ : Fin registerCount → ℕ} (hl : SubExecNat l regs₀ .halt regs₁) :
    SubExecNat (.node n l r) regs₀ .halt regs₁ :=
  ProgramTree.SubtreeExecution.nodeLeftHalt (root := registerDAG) (regs₁ := regs₁)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    hl

theorem subExecNat_nodeLeftBrk1 {n : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ : Fin registerCount → ℕ} (hl : SubExecNat l regs₀ (.brk 1) regs₁) :
    SubExecNat (.node n l r) regs₀ .norm regs₁ :=
  ProgramTree.SubtreeExecution.nodeLeftBrk1 (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    hl

theorem subExecNat_nodeLeftCont {n d : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ : Fin registerCount → ℕ} (hd : 0 < d)
    (hl : SubExecNat l regs₀ (.cont d) regs₁) :
    SubExecNat (.node n l r) regs₀ (.cont d) regs₁ :=
  ProgramTree.SubtreeExecution.nodeLeftCont (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    hd hl

theorem subExecNat_nodeSeqHalt {n : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ .halt regs₂) :
    SubExecNat (.node n l r) regs₀ .halt regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqHalt (root := registerDAG) (regs₂ := regs₂)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmHalts_of_reachesPos h1 h2) hl hr

theorem subExecNat_nodeSeqNorm {n : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ .norm regs₂) :
    SubExecNat (.node n l r) regs₀ .norm regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqNorm (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmReachesPos_trans h1 h2) hl hr

theorem subExecNat_nodeSeqBrk {n d : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ} (hd : 0 < d)
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.brk d) regs₂) :
    SubExecNat (.node n l r) regs₀ (.brk d) regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqBrk (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmReachesPos_trans h1 h2) hd hl hr

theorem subExecNat_nodeSeqContEsc {n d : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.cont (d + 2)) regs₂) :
    SubExecNat (.node n l r) regs₀ (.cont (d + 1)) regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqContEsc (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmReachesPos_trans h1 h2) hl hr

theorem subExecNat_nodeSeqContLoop {n : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ regs₃ : Fin registerCount → ℕ} {ex : ProgramTree.Exit}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.cont 1) regs₂)
    (ih : SubExecNat (.node n l r) regs₂ ex regs₃) :
    SubExecNat (.node n l r) regs₀ ex regs₃ :=
  ProgramTree.SubtreeExecution.nodeSeqContLoop (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmReachesPos_trans h1 h2) (fun h1 h2 => rmHalts_of_reachesPos h1 h2) hl hr ih


theorem subExecNat_decCont1_zero (r : Fin registerCount) {regs : Fin registerCount → ℕ}
    (hz : regs r = 0) : SubExecNat (.leaf (.decCont1 r)) regs (.contBrk 2) regs := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    ProgramTree.program_decCont1_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub (registerDAG_instruction id k₀)
  have destination := Option.some.inj (atZero.symm.trans htgt)
  subst tgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, instruction, hz])

theorem subExecNat_decCont1_succ {r : Fin registerCount} {regs : Fin registerCount →
    ℕ} {v : ℕ}
    (hsucc : regs r = v + 1) :
      SubExecNat (.leaf (.decCont1 r)) regs (.cont 1) (OpenTuring.Store.set regs r v) := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    ProgramTree.program_decCont1_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub (registerDAG_instruction id k₀)
  have destination := Option.some.inj (atPositive.symm.trans htgt)
  subst tgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, instruction, hsucc])

theorem subExecNat_decCont1_succ_eq {r : Fin registerCount}
    {regs regs₁ : Fin registerCount → ℕ} {v : ℕ}
    (hsucc : regs r = v + 1) (hupd : OpenTuring.Store.set regs r v = regs₁) :
    SubExecNat (.leaf (.decCont1 r)) regs (.cont 1) regs₁ :=
  hupd ▸ subExecNat_decCont1_succ hsucc

theorem subExecNat_nodeSeqContBrk1 {n : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.contBrk 1) regs₂) :
    SubExecNat (.node n l r) regs₀ .norm regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqContBrk1 (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmReachesPos_trans h1 h2) hl hr

theorem subExecNat_nodeSeqContBrkEsc {n d : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.contBrk (d + 2)) regs₂) :
    SubExecNat (.node n l r) regs₀ (.contBrk (d + 1)) regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqContBrkEsc (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmReachesPos_trans h1 h2) hl hr


end Berkeley_279.Search
