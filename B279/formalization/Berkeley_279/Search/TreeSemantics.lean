/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Berkeley_279.Search.TreeResolution
public import Berkeley_279.Search.RegisterPlacement
public import OpenTuring.RegisterMachine.Tree.NatExecution
public import OpenTuring.Machine.Simulation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.SplitIfs

/-! Positive execution of primitive instructions and structured tree exits. -/

@[expose] public section

namespace Berkeley_279.Search
open OpenTuring.Calculus.CGB2
open TreeData OpenTuring
open OpenTuring.RegisterMachine (ProgramTree DAGPrim)

open OpenTuring.RegisterMachine.ProgramTree (NatExecution)

/- The search API specializes the native execution rules to this resolved tree. -/

def RMReachesPos (s₁ s₂ : RegisterMachine.State (Fin registerCount) (Fin registerDAG.size)) : Prop :=
  NatExecution.Reaches registerDAG (fun _ => .halt) s₁ s₂

theorem rmReachesPos_step {s₁ s₂ : RegisterMachine.State (Fin registerCount) (Fin registerDAG.size)}
    (h : RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt)) s₁ = some s₂) : RMReachesPos s₁ s₂ :=
  NatExecution.Reaches.single h

theorem rmReachesPos_trans {s₁ s₂ s₃ : RegisterMachine.State (Fin registerCount) (Fin registerDAG.size)}
    (h1 : RMReachesPos s₁ s₂) (h2 : RMReachesPos s₂ s₃) : RMReachesPos s₁ s₃ :=
  NatExecution.Reaches.trans h1 h2

theorem rmHalts_of_reachesPos {s₁ s₂ : RegisterMachine.State (Fin registerCount) (Fin registerDAG.size)}
    (h1 : RMReachesPos s₁ s₂) (h2 : OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt))) s₂) :
    OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt))) s₁ :=
  NatExecution.Reaches.prepend_halt h1 h2

def SubExecNat (u : ProgramTree registerCount) (regs₀ : Fin registerCount → ℕ)
    (ex : ProgramTree.Exit) (regs₁ : Fin registerCount → ℕ) : Prop :=
  NatExecution registerDAG (fun _ => .halt) u regs₀ ex regs₁

theorem subExecNat_inc (r : Fin registerCount) (regs : Fin registerCount → ℕ) :
    SubExecNat (.leaf (.inc r)) regs .norm (OpenTuring.Store.set regs r (regs r + 1)) :=
  NatExecution.inc registerDAG_wellFormed r regs

theorem subExecNat_decZero (r : Fin registerCount) {regs : Fin registerCount → ℕ}
    (hz : regs r = 0) : SubExecNat (.leaf (.dec r)) regs (.brk 1) regs :=
  NatExecution.decZero registerDAG_wellFormed registerDAG_depths r hz

theorem subExecNat_decSucc {r : Fin registerCount} {regs : Fin registerCount → ℕ} {v : ℕ}
    (hsucc : regs r = v + 1) : SubExecNat (.leaf (.dec r)) regs .norm (OpenTuring.Store.set regs r v) :=
  NatExecution.decSucc registerDAG_wellFormed registerDAG_depths hsucc

theorem subExecNat_clrDec (r : Fin registerCount) (regs : Fin registerCount → ℕ) :
    SubExecNat (.leaf (.clrDec r)) regs .norm (OpenTuring.Store.set regs r 0) :=
  NatExecution.clrDec registerDAG_wellFormed r regs

theorem subExecNat_breakTo (d : ℕ) (regs : Fin registerCount → ℕ) :
    SubExecNat (.leaf (.breakTo d)) regs (.brk d) regs :=
  NatExecution.breakTo registerDAG_wellFormed d regs

theorem subExecNat_continueTo (d : ℕ) (regs : Fin registerCount → ℕ) :
    SubExecNat (.leaf (.continueTo d)) regs (.cont d) regs :=
  NatExecution.continueTo registerDAG_wellFormed d regs

theorem subExecNat_incContinue (r : Fin registerCount) (d : ℕ) (regs : Fin registerCount →
    ℕ) :
    SubExecNat (.leaf (.incContinue r d)) regs (.cont d) (OpenTuring.Store.set regs r (regs r + 1)) :=
  NatExecution.incContinue registerDAG_wellFormed r d regs

theorem subExecNat_halt (regs : Fin registerCount → ℕ) :
    SubExecNat (.leaf .halt) regs .halt regs :=
  NatExecution.halt registerDAG_wellFormed regs

theorem subExecNat_inc_eq {r : Fin registerCount} {regs regs₁ : Fin registerCount → ℕ}
    (hupd : OpenTuring.Store.set regs r (regs r + 1) = regs₁) :
    SubExecNat (.leaf (.inc r)) regs .norm regs₁ :=
  NatExecution.inc_eq registerDAG_wellFormed hupd

theorem subExecNat_decSucc_eq {r : Fin registerCount} {regs regs₁ : Fin registerCount →
    ℕ} {v : ℕ}
    (hsucc : regs r = v + 1) (hupd : OpenTuring.Store.set regs r v = regs₁) :
    SubExecNat (.leaf (.dec r)) regs .norm regs₁ :=
  NatExecution.decSucc_eq registerDAG_wellFormed registerDAG_depths hsucc hupd

theorem subExecNat_incContinue_eq {r : Fin registerCount} {d : ℕ}
    {regs regs₁ : Fin registerCount → ℕ}
    (hupd : OpenTuring.Store.set regs r (regs r + 1) = regs₁) :
    SubExecNat (.leaf (.incContinue r d)) regs (.cont d) regs₁ :=
  NatExecution.incContinue_eq registerDAG_wellFormed hupd

theorem subExecNat_clrDec_eq {r : Fin registerCount} {regs regs₁ : Fin registerCount → ℕ}
    (hupd : OpenTuring.Store.set regs r 0 = regs₁) :
    SubExecNat (.leaf (.clrDec r)) regs .norm regs₁ :=
  NatExecution.clrDec_eq registerDAG_wellFormed hupd

abbrev natSubtreeReach (a : Fin registerDAG.size) (x : Fin registerCount → Nat)
    (b : Fin registerDAG.size) (y : Fin registerCount → Nat) : Prop :=
  RMReachesPos ⟨a, x⟩ ⟨b, y⟩

abbrev natSubtreeHalt (pc : Fin registerDAG.size) (regs : Fin registerCount → Nat) : Prop :=
  OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt))) ⟨pc, regs⟩

theorem subExecNat_nodeLeftHalt {n : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ : Fin registerCount → ℕ} (hl : SubExecNat l regs₀ .halt regs₁) :
    SubExecNat (.node n l r) regs₀ .halt regs₁ :=
  NatExecution.nodeLeftHalt hl

theorem subExecNat_nodeLeftBrk1 {n : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ : Fin registerCount → ℕ} (hl : SubExecNat l regs₀ (.brk 1) regs₁) :
    SubExecNat (.node n l r) regs₀ .norm regs₁ :=
  NatExecution.nodeLeftBrk1 hl

theorem subExecNat_nodeLeftCont {n d : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ : Fin registerCount → ℕ} (hd : 0 < d)
    (hl : SubExecNat l regs₀ (.cont d) regs₁) :
    SubExecNat (.node n l r) regs₀ (.cont d) regs₁ :=
  NatExecution.nodeLeftCont hd hl

theorem subExecNat_nodeSeqHalt {n : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ .halt regs₂) :
    SubExecNat (.node n l r) regs₀ .halt regs₂ :=
  NatExecution.nodeSeqHalt registerDAG_wellFormed hl hr

theorem subExecNat_nodeSeqNorm {n : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ .norm regs₂) :
    SubExecNat (.node n l r) regs₀ .norm regs₂ :=
  NatExecution.nodeSeqNorm registerDAG_wellFormed hl hr

theorem subExecNat_nodeSeqBrk {n d : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ} (hd : 0 < d)
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.brk d) regs₂) :
    SubExecNat (.node n l r) regs₀ (.brk d) regs₂ :=
  NatExecution.nodeSeqBrk registerDAG_wellFormed hd hl hr

theorem subExecNat_nodeSeqContEsc {n d : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.cont (d + 2)) regs₂) :
    SubExecNat (.node n l r) regs₀ (.cont (d + 1)) regs₂ :=
  NatExecution.nodeSeqContEsc registerDAG_wellFormed hl hr

theorem subExecNat_nodeSeqContLoop {n : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ regs₃ : Fin registerCount → ℕ} {ex : ProgramTree.Exit}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.cont 1) regs₂)
    (ih : SubExecNat (.node n l r) regs₂ ex regs₃) :
    SubExecNat (.node n l r) regs₀ ex regs₃ :=
  NatExecution.nodeSeqContLoop registerDAG_wellFormed hl hr ih

theorem subExecNat_decCont1_zero (r : Fin registerCount) {regs : Fin registerCount → ℕ}
    (hz : regs r = 0) : SubExecNat (.leaf (.decCont1 r)) regs (.contBrk 2) regs :=
  NatExecution.decCont1_zero registerDAG_wellFormed (registerDAG_instruction id) r hz

theorem subExecNat_decCont1_succ {r : Fin registerCount} {regs : Fin registerCount →
    ℕ} {v : ℕ}
    (hsucc : regs r = v + 1) :
      SubExecNat (.leaf (.decCont1 r)) regs (.cont 1) (OpenTuring.Store.set regs r v) :=
  NatExecution.decCont1_succ registerDAG_wellFormed (registerDAG_instruction id) hsucc

theorem subExecNat_decCont1_succ_eq {r : Fin registerCount}
    {regs regs₁ : Fin registerCount → ℕ} {v : ℕ}
    (hsucc : regs r = v + 1) (hupd : OpenTuring.Store.set regs r v = regs₁) :
    SubExecNat (.leaf (.decCont1 r)) regs (.cont 1) regs₁ :=
  NatExecution.decCont1_succ_eq registerDAG_wellFormed (registerDAG_instruction id) hsucc hupd

theorem subExecNat_nodeSeqContBrk1 {n : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.contBrk 1) regs₂) :
    SubExecNat (.node n l r) regs₀ .norm regs₂ :=
  NatExecution.nodeSeqContBrk1 registerDAG_wellFormed hl hr

theorem subExecNat_nodeSeqContBrkEsc {n d : ℕ} {l r : ProgramTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.contBrk (d + 2)) regs₂) :
    SubExecNat (.node n l r) regs₀ (.contBrk (d + 1)) regs₂ :=
  NatExecution.nodeSeqContBrkEsc registerDAG_wellFormed hl hr

end Berkeley_279.Search
