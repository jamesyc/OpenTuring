/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from the constructive simulation; see OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.RegisterMachine.Tree.Execution

/-! Native runs of structured register programs. Live exits carry a positive
number of steps, suitable for a forward simulation. A halt has no post-state.
As in `SubtreeExecution`, a live exit is conditional on a resolved target. -/

@[expose] public section

namespace OpenTuring.RegisterMachine.ProgramTree

variable {R : Nat} (root : ProgramTree R) (fallback : Program (Fin R) (Fin root.size))

/-- Keep the positive step count in the form consumed by native simulations. -/
def NatExecution.Reaches (s₁ s₂ : State (Fin R) (Fin root.size)) : Prop :=
  ∃ k : Nat, 0 < k ∧ PartialRun.advance (step (root.programWithFallback id fallback)) s₁ k = some s₂

/-- Every located occurrence of the subtree executes in the native program. -/
abbrev NatExecution :=
  SubtreeExecution (root := root) (Regs := Fin R → Nat)
    (fun a x b y => NatExecution.Reaches root fallback ⟨a, x⟩ ⟨b, y⟩)
    (fun a x => PartialRun.Halts (step (root.programWithFallback id fallback)) ⟨a, x⟩)

namespace NatExecution

variable {root fallback} {s₁ s₂ s₃ : State (Fin R) (Fin root.size)}

theorem Reaches.single (h : step (root.programWithFallback id fallback) s₁ = some s₂) :
    Reaches root fallback s₁ s₂ :=
  ⟨1, Nat.zero_lt_one, by rw [PartialRun.advance_succ_left, h]; rfl⟩

theorem Reaches.trans (first : Reaches root fallback s₁ s₂) (last : Reaches root fallback s₂ s₃) :
    Reaches root fallback s₁ s₃ := by
  obtain ⟨k₁, hk₁, hr₁⟩ := first
  obtain ⟨k₂, _, hr₂⟩ := last
  exact ⟨k₁ + k₂, Nat.add_pos_left hk₁ _, PartialRun.advance_join hr₁ hr₂⟩

theorem Reaches.prepend_halt (run : Reaches root fallback s₁ s₂)
    (halt : PartialRun.Halts (step (root.programWithFallback id fallback)) s₂) :
    PartialRun.Halts (step (root.programWithFallback id fallback)) s₁ := by
  obtain ⟨_, _, ran⟩ := run
  exact (PartialRun.halts_iff_of_advance ran).mpr halt

variable (formed : root.wellFormed = true) (depths : root.requiredDepths = (0, 0))
  (resolved : ∀ pc : Fin root.size,
    root.instruction? id pc.val = some (root.programWithFallback id fallback pc))

include formed in
theorem inc (r : Fin R) (regs : Fin R → Nat) :
    NatExecution root fallback (.leaf (.inc r)) regs .norm (Store.set regs r (regs r + 1)) := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : root.programWithFallback id fallback k₀ = .inc r tgt :=
    program_inc_of_leaf (mapReg := id) formed hloc hsub htgt
  exact Reaches.single (by simp [step, hprog])

include formed depths in
theorem decZero (r : Fin R) {regs : Fin R → Nat}
    (hz : regs r = 0) : NatExecution root fallback (.leaf (.dec r)) regs (.brk 1) regs := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨_, _, atZero, _, instruction⟩ :=
    program_dec_of_leaf (mapReg := id) (fallback := fallback)
      formed hloc depths hsub
  cases Option.some.inj (atZero.symm.trans htgt)
  exact Reaches.single (by simp [step, instruction, hz])

include formed depths in
theorem decSucc {r : Fin R} {regs : Fin R → Nat} {v : Nat}
    (hsucc : regs r = v + 1) : NatExecution root fallback (.leaf (.dec r)) regs .norm (Store.set regs r v) := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨_, _, _, atPositive, instruction⟩ :=
    program_dec_of_leaf (mapReg := id) (fallback := fallback)
      formed hloc depths hsub
  cases Option.some.inj (atPositive.symm.trans htgt)
  exact Reaches.single (by simp [step, instruction, hsucc])

include formed in
theorem clrDec (r : Fin R) (regs : Fin R → Nat) :
    NatExecution root fallback (.leaf (.clrDec r)) regs .norm (Store.set regs r 0) := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : root.programWithFallback id fallback k₀ = .decNZ r tgt k₀ :=
    program_clrDec_of_leaf (mapReg := id) formed hloc hsub htgt
  have hloop : ∀ v : Nat, ∀ rs : Fin R → Nat, rs r = v →
      Reaches root fallback ⟨k₀, rs⟩ ⟨tgt, Store.set rs r 0⟩ := by
    intro v
    induction v with
    | zero =>
      intro rs hrz
      have hupd : Store.set rs r 0 = rs := hrz ▸ Store.set_same rs r
      rw [hupd]
      exact Reaches.single (by simp [step, hprog, hrz])
    | succ m ih =>
      intro rs hrsucc
      have h1 : Reaches root fallback ⟨k₀, rs⟩ ⟨k₀, Store.set rs r m⟩ :=
        Reaches.single (by simp [step, hprog, hrsucc])
      have h2 := ih (Store.set rs r m) (by simp [Store.set])
      rw [Store.set_set] at h2
      exact Reaches.trans h1 h2
  exact hloop (regs r) regs rfl

include formed in
theorem breakTo (d : Nat) (regs : Fin R → Nat) :
    NatExecution root fallback (.leaf (.breakTo d)) regs (.brk d) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : root.programWithFallback id fallback k₀ = .jmp tgt :=
    program_breakTo_of_leaf (mapReg := id) formed hloc hsub htgt
  exact Reaches.single (by simp [step, hprog])

include formed in
theorem continueTo (d : Nat) (regs : Fin R → Nat) :
    NatExecution root fallback (.leaf (.continueTo d)) regs (.cont d) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : root.programWithFallback id fallback k₀ = .jmp tgt :=
    program_continueTo_of_leaf (mapReg := id) formed hloc hsub htgt
  exact Reaches.single (by simp [step, hprog])

include formed in
theorem incContinue (r : Fin R) (d : Nat) (regs : Fin R → Nat) :
    NatExecution root fallback (.leaf (.incContinue r d)) regs (.cont d) (Store.set regs r (regs r + 1)) := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : root.programWithFallback id fallback k₀ = .inc r tgt :=
    program_incContinue_of_leaf (mapReg := id) formed hloc hsub htgt
  exact Reaches.single (by simp [step, hprog])

include formed in
theorem halt (regs : Fin R → Nat) :
    NatExecution root fallback (.leaf .halt) regs .halt regs := by
  intro pref k₀ hsub hloc
  have hprog : root.programWithFallback id fallback k₀ = .halt :=
    program_halt_of_leaf (mapReg := id) formed hloc hsub
  exact ⟨0, _, rfl, by simp [step, hprog]⟩

include formed in
theorem inc_eq {r : Fin R} {regs regs₁ : Fin R → Nat}
    (hupd : Store.set regs r (regs r + 1) = regs₁) :
    NatExecution root fallback (.leaf (.inc r)) regs .norm regs₁ :=
  hupd ▸ inc formed r regs

include formed depths in
theorem decSucc_eq {r : Fin R} {regs regs₁ : Fin R → Nat} {v : Nat}
    (hsucc : regs r = v + 1) (hupd : Store.set regs r v = regs₁) :
    NatExecution root fallback (.leaf (.dec r)) regs .norm regs₁ :=
  hupd ▸ decSucc formed depths hsucc

include formed in
theorem incContinue_eq {r : Fin R} {d : Nat}
    {regs regs₁ : Fin R → Nat}
    (hupd : Store.set regs r (regs r + 1) = regs₁) :
    NatExecution root fallback (.leaf (.incContinue r d)) regs (.cont d) regs₁ :=
  hupd ▸ incContinue formed r d regs

include formed in
theorem clrDec_eq {r : Fin R} {regs regs₁ : Fin R → Nat}
    (hupd : Store.set regs r 0 = regs₁) :
    NatExecution root fallback (.leaf (.clrDec r)) regs .norm regs₁ :=
  hupd ▸ clrDec formed r regs

include formed resolved in
theorem decCont1_zero (r : Fin R) {regs : Fin R → Nat}
    (hz : regs r = 0) : NatExecution root fallback (.leaf (.decCont1 r)) regs (.contBrk 2) regs := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨_, _, atZero, _, instruction⟩ :=
    program_decCont1_of_leaf (mapReg := id) formed hloc hsub (resolved k₀)
  cases Option.some.inj (atZero.symm.trans htgt)
  exact Reaches.single (by simp [step, instruction, hz])

include formed resolved in
theorem decCont1_succ {r : Fin R} {regs : Fin R → Nat} {v : Nat}
    (hsucc : regs r = v + 1) :
      NatExecution root fallback (.leaf (.decCont1 r)) regs (.cont 1) (Store.set regs r v) := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨_, _, _, atPositive, instruction⟩ :=
    program_decCont1_of_leaf (mapReg := id) formed hloc hsub (resolved k₀)
  cases Option.some.inj (atPositive.symm.trans htgt)
  exact Reaches.single (by simp [step, instruction, hsucc])

include formed resolved in
theorem decCont1_succ_eq {r : Fin R}
    {regs regs₁ : Fin R → Nat} {v : Nat}
    (hsucc : regs r = v + 1) (hupd : Store.set regs r v = regs₁) :
    NatExecution root fallback (.leaf (.decCont1 r)) regs (.cont 1) regs₁ :=
  hupd ▸ decCont1_succ formed resolved hsucc

theorem nodeLeftHalt {n : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ : Fin R → Nat} (hl : NatExecution root fallback l regs₀ .halt regs₁) :
    NatExecution root fallback (.node n l r) regs₀ .halt regs₁ :=
  SubtreeExecution.nodeLeftHalt hl

theorem nodeLeftBrk1 {n : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ : Fin R → Nat} (hl : NatExecution root fallback l regs₀ (.brk 1) regs₁) :
    NatExecution root fallback (.node n l r) regs₀ .norm regs₁ :=
  SubtreeExecution.nodeLeftBrk1 hl

theorem nodeLeftCont {n d : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ : Fin R → Nat} (hd : 0 < d)
    (hl : NatExecution root fallback l regs₀ (.cont d) regs₁) :
    NatExecution root fallback (.node n l r) regs₀ (.cont d) regs₁ :=
  SubtreeExecution.nodeLeftCont hd hl

include formed in
theorem nodeSeqHalt {n : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Fin R → Nat}
    (hl : NatExecution root fallback l regs₀ .norm regs₁) (hr : NatExecution root fallback r regs₁ .halt regs₂) :
    NatExecution root fallback (.node n l r) regs₀ .halt regs₂ :=
  SubtreeExecution.nodeSeqHalt formed (fun h k => Reaches.prepend_halt h k) hl hr

include formed in
theorem nodeSeqNorm {n : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Fin R → Nat}
    (hl : NatExecution root fallback l regs₀ .norm regs₁) (hr : NatExecution root fallback r regs₁ .norm regs₂) :
    NatExecution root fallback (.node n l r) regs₀ .norm regs₂ :=
  SubtreeExecution.nodeSeqNorm formed (fun h k => Reaches.trans h k) hl hr

include formed in
theorem nodeSeqBrk {n d : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Fin R → Nat} (hd : 0 < d)
    (hl : NatExecution root fallback l regs₀ .norm regs₁) (hr : NatExecution root fallback r regs₁ (.brk d) regs₂) :
    NatExecution root fallback (.node n l r) regs₀ (.brk d) regs₂ :=
  SubtreeExecution.nodeSeqBrk formed (fun h k => Reaches.trans h k) hd hl hr

include formed in
theorem nodeSeqContEsc {n d : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Fin R → Nat}
    (hl : NatExecution root fallback l regs₀ .norm regs₁) (hr : NatExecution root fallback r regs₁ (.cont (d + 2)) regs₂) :
    NatExecution root fallback (.node n l r) regs₀ (.cont (d + 1)) regs₂ :=
  SubtreeExecution.nodeSeqContEsc formed (fun h k => Reaches.trans h k) hl hr

include formed in
theorem nodeSeqContLoop {n : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ regs₃ : Fin R → Nat} {ex : ProgramTree.Exit}
    (hl : NatExecution root fallback l regs₀ .norm regs₁) (hr : NatExecution root fallback r regs₁ (.cont 1) regs₂)
    (ih : NatExecution root fallback (.node n l r) regs₂ ex regs₃) :
    NatExecution root fallback (.node n l r) regs₀ ex regs₃ :=
  SubtreeExecution.nodeSeqContLoop formed (fun h k => Reaches.trans h k) (fun h k => Reaches.prepend_halt h k) hl hr ih

include formed in
theorem nodeSeqContBrk1 {n : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Fin R → Nat}
    (hl : NatExecution root fallback l regs₀ .norm regs₁) (hr : NatExecution root fallback r regs₁ (.contBrk 1) regs₂) :
    NatExecution root fallback (.node n l r) regs₀ .norm regs₂ :=
  SubtreeExecution.nodeSeqContBrk1 formed (fun h k => Reaches.trans h k) hl hr

include formed in
theorem nodeSeqContBrkEsc {n d : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Fin R → Nat}
    (hl : NatExecution root fallback l regs₀ .norm regs₁) (hr : NatExecution root fallback r regs₁ (.contBrk (d + 2)) regs₂) :
    NatExecution root fallback (.node n l r) regs₀ (.contBrk (d + 1)) regs₂ :=
  SubtreeExecution.nodeSeqContBrkEsc formed (fun h k => Reaches.trans h k) hl hr

include formed depths

/-- Run a countdown whose body implements a transition on a logical accumulator.
The output law is supplied as equations, so clients can reuse an existing iterator. -/
theorem countdown {α : Type} {n : Nat} {body : ProgramTree R}
    (src : Fin R) (f : Nat → α → Fin R → Nat)
    (read : ∀ k a, f k a src = k)
    (dec : ∀ k a, Store.set (f (k+1) a) src k = f k a)
    (step : α → α) (run : ∀ k a, NatExecution root fallback body (f k a) (.cont 1) (f k (step a)))
    (iter : Nat → α → α) (zero : ∀ a, iter 0 a = a)
    (succ : ∀ k a, iter (k+1) a = iter k (step a)) (k : Nat) (a : α) :
    NatExecution root fallback (.node n (.leaf (.dec src)) body)
      (f k a) .norm (f 0 (iter k a)) := by
  induction k generalizing a with
  | zero =>
    rw [zero]
    exact nodeLeftBrk1 (decZero formed depths src (read 0 a))
  | succ k ih =>
    rw [succ]
    exact nodeSeqContLoop formed (decSucc_eq formed depths (read (k+1) a) (dec k a))
      (run k a) (ih (step a))

/-- Drain one slot into a second. The frame laws certify separation and preservation
of all unrelated slots without choosing a register layout. -/
theorem transfer (src dst : Fin R) (f : Nat → Nat → Fin R → Nat)
    (read : ∀ x y, f x y src = x)
    (dec : ∀ x y, Store.set (f (x+1) y) src x = f x y)
    (add : ∀ x y, Store.set (f x y) dst (f x y dst + 1) = f x (y+1))
    (x y : Nat) : NatExecution root fallback
      (.node 2 (.leaf (.dec src)) (.leaf (.incContinue dst 1))) (f x y) .norm (f 0 (y+x)) := by
  exact countdown formed depths src f read dec Nat.succ
    (fun i j => incContinue_eq formed (add i j)) (fun i j => j+i)
    (fun _ => rfl) (fun _ _ => (Nat.succ_add ..).symm) x y

/-- Drain a source into two accumulators, in instruction order. -/
theorem copyTwo (src dst₁ dst₂ : Fin R) (f : Nat → Nat → Nat → Fin R → Nat)
    (read : ∀ x y z, f x y z src = x)
    (dec : ∀ x y z, Store.set (f (x+1) y z) src x = f x y z)
    (add₁ : ∀ x y z, Store.set (f x y z) dst₁ (f x y z dst₁ + 1) = f x (y+1) z)
    (add₂ : ∀ x y z, Store.set (f x y z) dst₂ (f x y z dst₂ + 1) = f x y (z+1))
    (x y z : Nat) : NatExecution root fallback
      (.node 3 (.leaf (.dec src)) (.node 2 (.leaf (.inc dst₁)) (.leaf (.incContinue dst₂ 2))))
      (f x y z) .norm (f 0 (y+x) (z+x)) := by
  exact countdown formed depths src (fun i p => f i p.1 p.2) (fun _ _ => read ..)
    (fun _ _ => dec ..) (fun p : Nat × Nat => (p.1+1, p.2+1))
    (fun i p => nodeSeqContEsc formed (inc_eq formed (add₁ i p.1 p.2))
      (incContinue_eq formed (add₂ i (p.1+1) p.2)))
    (fun i p => (p.1+i, p.2+i)) (fun _ => rfl)
    (by intros; simp only [Nat.succ_add, Nat.add_succ]) x (y,z)

end NatExecution
end OpenTuring.RegisterMachine.ProgramTree
