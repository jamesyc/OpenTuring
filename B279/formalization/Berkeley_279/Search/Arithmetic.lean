/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Berkeley_279.Search.TreeSemantics
public import OpenTuring.RegisterMachine.LoopInvariant
public import OpenTuring.Calculus.CGB2.Codes

/-! Arithmetic macros for the proof-search tree. Shared countdown and diagonal
invariants separate the mathematics from this machine's register placement. -/

open OpenTuring.Encoding.Pairing

@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Berkeley_279.Search
open TreeData OpenTuring
open OpenTuring.RegisterMachine (ProgramTree DAGPrim)
open OpenTuring.Calculus.CGB2

/-- A counted loop is proved from its zero exit and the two phases of one
iteration. The arithmetic induction is shared independently of register layout. -/
private theorem subExecNat_countdown {n : Nat} {l r : ProgramTree registerCount}
    (state : Nat → Nat → (Fin registerCount → Nat)) (fuel acc : Nat)
    (zero : ∀ a, SubExecNat l (state 0 a) (.brk 1) (state 0 a))
    (left : ∀ n a, SubExecNat l (state (n + 1) a) .norm (state n a))
    (right : ∀ n a, SubExecNat r (state n a) (.cont 1) (state n (a + 1))) :
    SubExecNat (.node n l r) (state fuel acc) .norm (state 0 (acc + fuel)) :=
  RegisterMachine.LoopInvariant.countdown
    (fun s t => SubExecNat (.node n l r) s .norm t) state (state 0)
    (fun a => subExecNat_nodeLeftBrk1 (zero a))
    (fun n a _ ih => subExecNat_nodeSeqContLoop (left n a) (right n a) ih) fuel acc

/-! ## Comparison, transfer, copying, pairing, and unpairing blocks -/

theorem registerNode_3_zero (np t w a d h s2 pl : ℕ) :
    SubExecNat registerNode_3 (Berkeley_279.Search.registers np t w a d h 0 s2 pl) .norm (Berkeley_279.Search.registers np t w a d h 0 s2 pl) :=
  subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨6, by decide⟩ rfl)

theorem registerNode_3_succ (np t w a d h v s2 pl : ℕ) :
    SubExecNat registerNode_3 (Berkeley_279.Search.registers np t w a d h (v + 1) s2 pl) (.cont 1)
      (Berkeley_279.Search.registers np t w a d h v s2 pl) := by
  have hdec : SubExecNat registerNode_1 (Berkeley_279.Search.registers np t w a d h (v + 1) s2 pl) .norm
      (Berkeley_279.Search.registers np t w a d h v s2 pl) :=
    subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
  exact subExecNat_nodeSeqContEsc hdec (subExecNat_continueTo 2 _)

theorem registerNode_5_zero (np t w a d h s2 pl : ℕ) :
    SubExecNat registerNode_5 (Berkeley_279.Search.registers np t w a d h 0 s2 pl) (.brk 1) (Berkeley_279.Search.registers np t w a d h 0 s2 pl) :=
  subExecNat_nodeSeqBrk (by decide) (registerNode_3_zero np t w a d h s2 pl) (subExecNat_breakTo 1 _)

theorem registerNode_5_succ (np t w a d h v s2 pl : ℕ) :
    SubExecNat registerNode_5 (Berkeley_279.Search.registers np t w a d h (v + 1) s2 pl) (.cont 1)
      (Berkeley_279.Search.registers np t w a d h v s2 pl) :=
  subExecNat_nodeLeftCont (by decide) (registerNode_3_succ np t w a d h v s2 pl)

theorem registerNode_6_runs (np t w a d s2 pl : ℕ) (h s1 : ℕ) :
    (h = s1 → SubExecNat registerNode_6 (Berkeley_279.Search.registers np t w a d h s1 s2 pl) .norm
      (Berkeley_279.Search.registers np t w a d 0 0 s2 pl)) ∧
    (h ≠ s1 →
      (∃ h' : ℕ, SubExecNat registerNode_6 (Berkeley_279.Search.registers np t w a d h s1 s2 pl) (.brk 1)
        (Berkeley_279.Search.registers np t w a d h' 0 s2 pl)) ∨
      (∃ s1' : ℕ, 0 < s1' ∧ SubExecNat registerNode_6 (Berkeley_279.Search.registers np t w a d h s1 s2 pl) .norm
        (Berkeley_279.Search.registers np t w a d 0 s1' s2 pl))) := by
  have heq_case : ∀ n : ℕ, SubExecNat registerNode_6 (Berkeley_279.Search.registers np t w a d n n s2 pl) .norm
      (Berkeley_279.Search.registers np t w a d 0 0 s2 pl) := by
    intro n; induction n with
    | zero => exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨5, by decide⟩ rfl)
    | succ m ih =>
      have hdec : SubExecNat registerNode_0 (Berkeley_279.Search.registers np t w a d (m + 1) (m + 1) s2 pl) .norm
          (Berkeley_279.Search.registers np t w a d m (m + 1) s2 pl) :=
        subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .hypothesis ⟨_, _, _, _, _, _, _, _, _⟩ _))
      exact subExecNat_nodeSeqContLoop hdec (registerNode_5_succ np t w a d m m s2 pl) ih
  have hlt_case : ∀ n d1 : ℕ, SubExecNat registerNode_6 (Berkeley_279.Search.registers np t w a d n (n + d1) s2 pl) .norm
      (Berkeley_279.Search.registers np t w a d 0 d1 s2 pl) := by
    intro n d1; induction n with
    | zero =>
      simp only [Nat.zero_add]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨5, by
        decide⟩ rfl)
    | succ m ih =>
      have hdec : SubExecNat registerNode_0 (Berkeley_279.Search.registers np t w a d (m + 1) (m + 1 + d1) s2 pl) .norm
          (Berkeley_279.Search.registers np t w a d m (m + 1 + d1) s2 pl) :=
        subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .hypothesis ⟨_, _, _, _, _, _, _, _, _⟩ _))
      have h5 : SubExecNat registerNode_5 (Berkeley_279.Search.registers np t w a d m (m + 1 + d1) s2 pl) (.cont 1)
          (Berkeley_279.Search.registers np t w a d m (m + d1) s2 pl) := by
        rw [show m + 1 + d1 = m + d1 + 1 by omega]
        exact registerNode_5_succ np t w a d m (m + d1) s2 pl
      exact subExecNat_nodeSeqContLoop hdec h5 ih
  have hgt_case : ∀ n d1 : ℕ,
    SubExecNat registerNode_6 (Berkeley_279.Search.registers np t w a d (n + (d1 + 1)) n s2 pl) (.brk 1)
      (Berkeley_279.Search.registers np t w a d d1 0 s2 pl) := by
    intro n d1; induction n with
    | zero =>
      simp only [Nat.zero_add]
      have hdec : SubExecNat registerNode_0 (Berkeley_279.Search.registers np t w a d (d1 + 1) 0 s2 pl) .norm
          (Berkeley_279.Search.registers np t w a d d1 0 s2 pl) :=
        subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .hypothesis ⟨_, _, _, _, _, _, _, _, _⟩ _))
      exact subExecNat_nodeSeqBrk (by decide) hdec (registerNode_5_zero np t w a d d1 s2 pl)
    | succ m ih =>
      have hdec : SubExecNat registerNode_0 (Berkeley_279.Search.registers np t w a d (m + 1 + (d1 + 1)) (m + 1) s2 pl) .norm
          (Berkeley_279.Search.registers np t w a d (m + (d1 + 1)) (m + 1) s2 pl) := by
        rw [show m + 1 + (d1 + 1) = (m + (d1 + 1)) + 1 by omega]
        exact subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .hypothesis ⟨_, _, _, _, _, _, _, _, _⟩ _))
      exact subExecNat_nodeSeqContLoop hdec (registerNode_5_succ np t w a d (m + (d1 + 1)) m s2 pl) ih
  constructor
  · rintro rfl; exact heq_case h
  · intro hne
    by_cases hlt : h < s1
    · refine Or.inr ⟨s1 - h, by omega, ?_⟩
      simpa [show h + (s1 - h) = s1 by omega] using hlt_case h (s1 - h)
    · refine Or.inl ⟨h - s1 - 1, ?_⟩
      simpa [show s1 + (h - s1 - 1 + 1) = h by omega] using hgt_case s1 (h - s1 - 1)

theorem registerNode_9_runs (np t w a d s1 s2 pl : ℕ) (h : ℕ) :
    SubExecNat registerNode_9 (Berkeley_279.Search.registers np t w a d h s1 s2 pl) .norm
      (Berkeley_279.Search.registers np t w a d 0 s1 s2 pl) := by
  induction h with
  | zero => exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨5, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_0 (Berkeley_279.Search.registers np t w a d (m + 1) s1 s2 pl) .norm
        (Berkeley_279.Search.registers np t w a d m s1 s2 pl) :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .hypothesis ⟨_, _, _, _, _, _, _, _, _⟩ _))
    exact subExecNat_nodeSeqContLoop hdec (subExecNat_continueTo 1 _) ih

theorem registerNode_10_runs (np t w a d s2 pl : ℕ) (h s1 : ℕ) :
    SubExecNat registerNode_10 (Berkeley_279.Search.registers np t w a d h s1 s2 pl) (.brk 1)
      (Berkeley_279.Search.registers np t w a d 0 0 s2 pl) := by
  induction s1 generalizing h with
  | zero =>
    exact subExecNat_nodeSeqBrk (by decide) (registerNode_9_runs np t w a d 0 s2 pl h)
      (registerNode_5_zero np t w a d 0 s2 pl)
  | succ m ih =>
    exact subExecNat_nodeSeqContLoop (registerNode_9_runs np t w a d (m + 1) s2 pl h)
      (registerNode_5_succ np t w a d 0 m s2 pl) (ih 0)

theorem registerNode_11_runs (np t w a d h s1 s2 pl : ℕ) :
    (h = s1 → SubExecNat registerNode_11 (Berkeley_279.Search.registers np t w a d h s1 s2 pl) .norm
      (Berkeley_279.Search.registers np t w a d 0 0 s2 pl)) ∧
    (h ≠ s1 → SubExecNat registerNode_11 (Berkeley_279.Search.registers np t w a d h s1 s2 pl) (.brk 1)
      (Berkeley_279.Search.registers np t w a d 0 0 s2 pl)) := by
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
        have hdec : SubExecNat registerNode_1 (Berkeley_279.Search.registers np t w a d 0 (v' + 1) s2 pl) .norm
            (Berkeley_279.Search.registers np t w a d 0 v' s2 pl) :=
          subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
        exact subExecNat_nodeSeqBrk (by decide) (subExecNat_nodeSeqNorm h6 hdec)
          (registerNode_10_runs np t w a d s2 pl 0 v')

theorem registerNode_19_runs (np t w a d h pl : ℕ) (s1 s2 : ℕ) :
    SubExecNat registerNode_19 (Berkeley_279.Search.registers np t w a d h s1 s2 pl) .norm
      (Berkeley_279.Search.registers np t w a d h (s1 + s2) 0 pl) :=
  subExecNat_countdown (fun n acc => Berkeley_279.Search.registers np t w a d h acc n pl) s2 s1
    (fun _ => subExecNat_decZero ⟨7, by decide⟩ rfl)
    (fun _ _ => subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₂ ⟨_, _, _, _, _, _, _, _, _⟩ _)))
    (fun _ _ => subExecNat_incContinue_eq (d := 1) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _)))

theorem registerNode_25_runs (np t a d h s1 pl : ℕ) (w s2 : ℕ) :
    SubExecNat registerNode_25 (Berkeley_279.Search.registers np t w a d h s1 s2 pl) .norm
      (Berkeley_279.Search.registers np t (w + s2) a d h s1 0 pl) :=
  subExecNat_countdown (fun n acc => Berkeley_279.Search.registers np t acc a d h s1 n pl) s2 w
    (fun _ => subExecNat_decZero ⟨7, by decide⟩ rfl)
    (fun _ _ => subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₂ ⟨_, _, _, _, _, _, _, _, _⟩ _)))
    (fun _ _ => subExecNat_incContinue_eq (d := 1) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .stack ⟨_, _, _, _, _, _, _, _, _⟩ _)))

theorem registerNode_28_runs (np t w a d pl : ℕ) (h s1 s2 : ℕ) :
    SubExecNat registerNode_28 (Berkeley_279.Search.registers np t w a d h s1 s2 pl) .norm
      (Berkeley_279.Search.registers np t w a d (h + s1) 0 s2 pl) :=
  subExecNat_countdown (fun n acc => Berkeley_279.Search.registers np t w a d acc n s2 pl) s1 h
    (fun _ => subExecNat_decZero ⟨6, by decide⟩ rfl)
    (fun _ _ => subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _)))
    (fun _ _ => subExecNat_incContinue_eq (d := 1) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .hypothesis ⟨_, _, _, _, _, _, _, _, _⟩ _)))

theorem registerNode_16_zero (np t w a d h s2 pl : ℕ) :
    SubExecNat registerNode_16 (Berkeley_279.Search.registers np t w a d h 0 s2 pl) .norm
      (Berkeley_279.Search.registers np t w a d h 0 s2 pl) :=
  subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨6, by decide⟩ rfl)

theorem registerNode_16_succ (np t w a d h c s2 pl : ℕ) :
    SubExecNat registerNode_16 (Berkeley_279.Search.registers np t w a d h (c + 1) s2 pl) (.cont 1)
      (Berkeley_279.Search.registers np t w a d h c (s2 + 1) pl) := by
  have hdec : SubExecNat registerNode_1 (Berkeley_279.Search.registers np t w a d h (c + 1) s2 pl) .norm
      (Berkeley_279.Search.registers np t w a d h c s2 pl) :=
    subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
  have hinc : SubExecNat registerNode_15 (Berkeley_279.Search.registers np t w a d h c s2 pl) (.cont 2)
      (Berkeley_279.Search.registers np t w a d h c (s2 + 1) pl) :=
    subExecNat_incContinue_eq (d := 2) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₂ ⟨_, _, _, _, _, _, _, _, _⟩ _))
  exact subExecNat_nodeSeqContEsc hdec hinc

theorem registerNode_22_step_zero (np t w a d h s2 pl : ℕ) :
    SubExecNat registerNode_22 (Berkeley_279.Search.registers np t w a d h 0 s2 pl) (.cont 1)
      (Berkeley_279.Search.registers np t w a d h (s2 + 1) 0 pl) := by
  have h19 := registerNode_19_runs np t w a d h pl 0 s2
  rw [Nat.zero_add] at h19
  have h20 : SubExecNat registerNode_20 (Berkeley_279.Search.registers np t w a d h 0 s2 pl) .norm
      (Berkeley_279.Search.registers np t w a d h s2 0 pl) :=
    subExecNat_nodeSeqNorm (registerNode_16_zero np t w a d h s2 pl) h19
  have hinc : SubExecNat registerNode_21 (Berkeley_279.Search.registers np t w a d h s2 0 pl) (.cont 2)
      (Berkeley_279.Search.registers np t w a d h (s2 + 1) 0 pl) :=
    subExecNat_incContinue_eq (d := 2) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
  exact subExecNat_nodeSeqContEsc h20 hinc

theorem registerNode_22_step_succ (np t w a d h c s2 pl : ℕ) :
    SubExecNat registerNode_22 (Berkeley_279.Search.registers np t w a d h (c + 1) s2 pl) (.cont 1)
      (Berkeley_279.Search.registers np t w a d h c (s2 + 1) pl) :=
  subExecNat_nodeLeftCont (by decide)
    (subExecNat_nodeLeftCont (by decide) (registerNode_16_succ np t w a d h c s2 pl))

theorem registerNode_23_le (np t a d_r h pl : ℕ) :
    ∀ k c s2 : ℕ, k ≤ c →
      SubExecNat registerNode_23 (Berkeley_279.Search.registers np t k a d_r h c s2 pl) .norm
        (Berkeley_279.Search.registers np t 0 a d_r h (c - k) (s2 + k) pl) := by
  intro k; induction k with
  | zero =>
    intro c s2 _; simp only [Nat.sub_zero,
      Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨2, by decide⟩ rfl)
  | succ m ih =>
    intro c s2 hle
    cases c with
    | zero => exact False.elim (Nat.not_succ_le_zero m hle)
    | succ c' =>
      have hdec : SubExecNat registerNode_14 (Berkeley_279.Search.registers np t (m + 1) a d_r h (c' + 1) s2 pl) .norm
          (Berkeley_279.Search.registers np t m a d_r h (c' + 1) s2 pl) :=
        subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .stack ⟨_, _, _, _, _, _, _, _, _⟩ _))
      have h22 := registerNode_22_step_succ np t m a d_r h c' s2 pl
      have ih' := ih c' (s2 + 1) (by omega)
      rw [show c' - m = c' + 1 - (m + 1) by omega, show s2 + 1 + m = s2 + (m + 1) by omega] at ih'
      exact subExecNat_nodeSeqContLoop hdec h22 ih'

theorem registerNode_23_step_diag (np t a d_r h pl : ℕ) :
    ∀ c s2 k' r1 r2 : ℕ,
      SubExecNat registerNode_23 (Berkeley_279.Search.registers np t k' a d_r h (c + s2 + 1) 0 pl) .norm
        (Berkeley_279.Search.registers np t 0 a d_r h r1 r2 pl) →
      SubExecNat registerNode_23 (Berkeley_279.Search.registers np t (k' + (c + 1)) a d_r h c s2 pl) .norm
        (Berkeley_279.Search.registers np t 0 a d_r h r1 r2 pl) := by
  intro c; induction c with
  | zero =>
    intro s2 k' r1 r2 hnx
    have hdec : SubExecNat registerNode_14 (Berkeley_279.Search.registers np t (k' + 1) a d_r h 0 s2 pl) .norm
        (Berkeley_279.Search.registers np t k' a d_r h 0 s2 pl) :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .stack ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have h22 := registerNode_22_step_zero np t k' a d_r h s2 pl
    rw [Nat.zero_add] at hnx; exact subExecNat_nodeSeqContLoop hdec h22 hnx
  | succ m ih =>
    intro s2 k' r1 r2 hnx
    have hdec : SubExecNat registerNode_14 (Berkeley_279.Search.registers np t (k' + (m + 1 + 1)) a d_r h (m + 1) s2 pl) .norm
        (Berkeley_279.Search.registers np t (k' + (m + 1)) a d_r h (m + 1) s2 pl) := by
      rw [show k' + (m + 1 + 1) = (k' + (m + 1)) + 1 by omega]
      exact subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .stack ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have h22 := registerNode_22_step_succ np t (k' + (m + 1)) a d_r h m s2 pl
    have ih' :=
      ih (s2 + 1) k' r1 r2 (by rw [show m + (s2 + 1) + 1 = m + 1 + s2 + 1 by omega]; exact hnx)
    exact subExecNat_nodeSeqContLoop hdec h22 ih'

theorem registerNode_23_diag (np t a d_r h pl w : ℕ) :
    SubExecNat registerNode_23 (Berkeley_279.Search.registers np t w a d_r h 0 0 pl) .norm
      (Berkeley_279.Search.registers np t 0 a d_r h (Cantor.unpairLeft w) (Cantor.unpairRight w) pl) :=
  RegisterMachine.LoopInvariant.cantor_unpair (fun s t => SubExecNat registerNode_23 s .norm t)
    (fun k c scratch => Berkeley_279.Search.registers np t k a d_r h c scratch pl)
    (registerNode_23_le np t a d_r h pl) (registerNode_23_step_diag np t a d_r h pl) w

theorem registerNode_26_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_26 (Berkeley_279.Search.registers np t w a d h 0 0 pl) .norm
      (Berkeley_279.Search.registers np t (Cantor.unpairRight w) a d h (Cantor.unpairLeft w) 0 pl) := by
  have h23 := registerNode_23_diag np t a d h pl w
  have h25 := registerNode_25_runs np t a d h (Cantor.unpairLeft w) pl 0 (Cantor.unpairRight w)
  rw [Nat.zero_add] at h25
  exact subExecNat_nodeSeqNorm h23 h25

theorem registerNode_29_runs (np t w a d pl : ℕ) :
    SubExecNat registerNode_29 (Berkeley_279.Search.registers np t w a d 0 0 0 pl) .norm
      (Berkeley_279.Search.registers np t (Cantor.unpairRight w) a d (Cantor.unpairLeft w) 0 0 pl) := by
  have h26 := registerNode_26_runs np t w a d 0 pl
  have h28 := registerNode_28_runs np t (Cantor.unpairRight w) a d pl 0 (Cantor.unpairLeft w) 0
  rw [Nat.zero_add] at h28
  exact subExecNat_nodeSeqNorm h26 h28

theorem registerNode_30_runs (np t w a d h s1 pl : ℕ) :
    (h = s1 → SubExecNat registerNode_30 (Berkeley_279.Search.registers np t w a d h s1 0 pl) .halt
      (Berkeley_279.Search.registers np t w a d 0 0 0 pl)) ∧
    (h ≠ s1 → SubExecNat registerNode_30 (Berkeley_279.Search.registers np t w a d h s1 0 pl) .norm
      (Berkeley_279.Search.registers np t (Cantor.unpairRight w) a d (Cantor.unpairLeft w) 0 0 pl)) := by
  constructor
  · intro heq
    exact subExecNat_nodeLeftHalt (subExecNat_nodeSeqHalt
      ((registerNode_11_runs np t w a d h s1 0 pl).1 heq) (subExecNat_halt _))
  · intro hne
    exact subExecNat_nodeSeqNorm
      (subExecNat_nodeLeftBrk1 ((registerNode_11_runs np t w a d h s1 0 pl).2 hne))
      (registerNode_29_runs np t w a d pl)

theorem registerNode_36_runs (t w a d h pl : ℕ) (np s1 s2 : ℕ) :
    SubExecNat registerNode_36 (Berkeley_279.Search.registers np t w a d h s1 s2 pl) .norm
      (Berkeley_279.Search.registers 0 t w a d h (s1 + np) (s2 + np) pl) := by
  change SubExecNat (.node 3 registerNode_33 registerNode_35) _ _ _
  simpa only [Nat.zero_add, Nat.add_zero] using
    subExecNat_countdown (n := 3) (l := registerNode_33) (r := registerNode_35)
      (fun n acc => Berkeley_279.Search.registers n t w a d h (s1 + acc) (s2 + acc) pl) np 0
      (fun _ => subExecNat_decZero ⟨0, by decide⟩ rfl)
      (fun _ _ => subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .candidate ⟨_, _, _, _, _, _, _, _, _⟩ _)))
      (fun _ _ => subExecNat_nodeSeqContEsc
        (subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₂ ⟨_, _, _, _, _, _, _, _, _⟩ _)))
        (subExecNat_incContinue_eq (d := 2) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))))

theorem registerNode_39_runs (t w a d h s2 pl : ℕ) (s1 np : ℕ) :
    SubExecNat registerNode_39 (Berkeley_279.Search.registers np t w a d h s1 s2 pl) (.contBrk 1)
      (Berkeley_279.Search.registers (np + s1 + 1) t w a d h 0 s2 pl) := by
  induction s1 generalizing np with
  | zero =>
    have hinc0 : SubExecNat registerNode_37 (Berkeley_279.Search.registers np t w a d h 0 s2 pl) .norm
        (Berkeley_279.Search.registers (np + 1) t w a d h 0 s2 pl) :=
      subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .candidate ⟨_, _, _, _, _, _, _, _, _⟩ _))
    rw [Nat.add_zero]
    exact subExecNat_nodeSeqContBrkEsc hinc0 (subExecNat_decCont1_zero ⟨6, by decide⟩ rfl)
  | succ m ih =>
    have hinc0 : SubExecNat registerNode_37 (Berkeley_279.Search.registers np t w a d h (m + 1) s2 pl) .norm
        (Berkeley_279.Search.registers (np + 1) t w a d h (m + 1) s2 pl) :=
      subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .candidate ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have hdec6 : SubExecNat registerNode_38 (Berkeley_279.Search.registers (np + 1) t w a d h (m + 1) s2 pl) (.cont 1)
        (Berkeley_279.Search.registers (np + 1) t w a d h m s2 pl) :=
      subExecNat_decCont1_succ_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have ih' := ih (np + 1)
    rw [show np + 1 + m + 1 = np + (m + 1) + 1 by omega] at ih'
    exact subExecNat_nodeSeqContLoop hinc0 hdec6 ih'

theorem registerNode_41_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_41 (Berkeley_279.Search.registers np t w a d h 0 0 pl) .norm
      (Berkeley_279.Search.registers (if pl = 0 then np + 1 else np) t w a d h 0 (if pl = 0 then np else 0) (pl - 1)) :=
        by
  cases pl with
  | zero =>
    simp only [↓reduceIte]
    have h32 : SubExecNat registerNode_32 (Berkeley_279.Search.registers np t w a d h 0 0 0) .norm
        (Berkeley_279.Search.registers np t w a d h 0 0 0) :=
      subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨8, by decide⟩ rfl)
    have h36 := registerNode_36_runs t w a d h 0 np 0 0
    have h39 := registerNode_39_runs t w a d h np 0 np 0
    simp only [Nat.zero_add] at h36 h39
    exact subExecNat_nodeSeqNorm h32 (subExecNat_nodeSeqContBrk1 h36 h39)
  | succ p =>
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hdec : SubExecNat registerNode_31 (Berkeley_279.Search.registers np t w a d h 0 0 (p + 1)) .norm
        (Berkeley_279.Search.registers np t w a d h 0 0 p) :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .pending ⟨_, _, _, _, _, _, _, _, _⟩ _))
    exact subExecNat_nodeLeftBrk1 (subExecNat_nodeSeqBrk (by decide) hdec (subExecNat_breakTo 1 _))

theorem registerNode_42_le (np t w a d h : ℕ) :
    ∀ k c s2 : ℕ, k ≤ c →
      SubExecNat registerNode_42 (Berkeley_279.Search.registers np t w a d h c s2 k) .norm
        (Berkeley_279.Search.registers np t w a d h (c - k) (s2 + k) 0) := by
  intro k; induction k with
  | zero =>
    intro c s2 _; simp only [Nat.sub_zero,
      Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨8, by decide⟩ rfl)
  | succ m ih =>
    intro c s2 hle
    cases c with
    | zero => exact False.elim (Nat.not_succ_le_zero m hle)
    | succ c' =>
      have hdec : SubExecNat registerNode_31 (Berkeley_279.Search.registers np t w a d h (c' + 1) s2 (m + 1)) .norm
          (Berkeley_279.Search.registers np t w a d h (c' + 1) s2 m) :=
        subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .pending ⟨_, _, _, _, _, _, _, _, _⟩ _))
      have h22 := registerNode_22_step_succ np t w a d h c' s2 m
      have ih' := ih c' (s2 + 1) (by omega)
      rw [show c' - m = c' + 1 - (m + 1) by omega, show s2 + 1 + m = s2 + (m + 1) by omega] at ih'
      exact subExecNat_nodeSeqContLoop hdec h22 ih'

theorem registerNode_42_step_diag (np t w a d h : ℕ) :
    ∀ c s2 k' r1 r2 : ℕ,
      SubExecNat registerNode_42 (Berkeley_279.Search.registers np t w a d h (c + s2 + 1) 0 k') .norm
        (Berkeley_279.Search.registers np t w a d h r1 r2 0) →
      SubExecNat registerNode_42 (Berkeley_279.Search.registers np t w a d h c s2 (k' + (c + 1))) .norm
        (Berkeley_279.Search.registers np t w a d h r1 r2 0) := by
  intro c; induction c with
  | zero =>
    intro s2 k' r1 r2 hnx
    have hdec : SubExecNat registerNode_31 (Berkeley_279.Search.registers np t w a d h 0 s2 (k' + 1)) .norm
        (Berkeley_279.Search.registers np t w a d h 0 s2 k') :=
      subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .pending ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have h22 := registerNode_22_step_zero np t w a d h s2 k'
    rw [Nat.zero_add] at hnx; exact subExecNat_nodeSeqContLoop hdec h22 hnx
  | succ m ih =>
    intro s2 k' r1 r2 hnx
    have hdec : SubExecNat registerNode_31 (Berkeley_279.Search.registers np t w a d h (m + 1) s2 (k' + (m + 1 + 1))) .norm
        (Berkeley_279.Search.registers np t w a d h (m + 1) s2 (k' + (m + 1))) := by
      rw [show k' + (m + 1 + 1) = (k' + (m + 1)) + 1 by omega]
      exact subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .pending ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have h22 := registerNode_22_step_succ np t w a d h m s2 (k' + (m + 1))
    have ih' :=
      ih (s2 + 1) k' r1 r2 (by rw [show m + (s2 + 1) + 1 = m + 1 + s2 + 1 by omega]; exact hnx)
    exact subExecNat_nodeSeqContLoop hdec h22 ih'

theorem registerNode_42_diag (np t w a d h pl : ℕ) :
    SubExecNat registerNode_42 (Berkeley_279.Search.registers np t w a d h 0 0 pl) .norm
      (Berkeley_279.Search.registers np t w a d h (Cantor.unpairLeft pl) (Cantor.unpairRight pl) 0) :=
  RegisterMachine.LoopInvariant.cantor_unpair (fun s t => SubExecNat registerNode_42 s .norm t)
    (fun k c scratch => Berkeley_279.Search.registers np t w a d h c scratch k)
    (registerNode_42_le np t w a d h) (registerNode_42_step_diag np t w a d h) pl

theorem registerNode_44_runs (np t w a d h s1 : ℕ) (pl s2 : ℕ) :
    SubExecNat registerNode_44 (Berkeley_279.Search.registers np t w a d h s1 s2 pl) .norm
      (Berkeley_279.Search.registers np t w a d h s1 0 (pl + s2)) :=
  subExecNat_countdown (fun n acc => Berkeley_279.Search.registers np t w a d h s1 n acc) s2 pl
    (fun _ => subExecNat_decZero ⟨7, by decide⟩ rfl)
    (fun _ _ => subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₂ ⟨_, _, _, _, _, _, _, _, _⟩ _)))
    (fun _ _ => subExecNat_incContinue_eq (d := 1) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .pending ⟨_, _, _, _, _, _, _, _, _⟩ _)))

theorem registerNode_45_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_45 (Berkeley_279.Search.registers np t w a d h 0 0 pl) .norm
      (Berkeley_279.Search.registers np t w a d h (Cantor.unpairLeft pl) 0 (Cantor.unpairRight pl)) := by
  have h42 := registerNode_42_diag np t w a d h pl
  have h44 := registerNode_44_runs np t w a d h (Cantor.unpairLeft pl) 0 (Cantor.unpairRight pl)
  rw [Nat.zero_add] at h44
  exact subExecNat_nodeSeqNorm h42 h44

theorem registerNode_47_runs (np t w d h s2 pl : ℕ) (a s1 : ℕ) :
    SubExecNat registerNode_47 (Berkeley_279.Search.registers np t w a d h s1 s2 pl) .norm
      (Berkeley_279.Search.registers np t w (a + s1) d h 0 s2 pl) :=
  subExecNat_countdown (fun n acc => Berkeley_279.Search.registers np t w acc d h n s2 pl) s1 a
    (fun _ => subExecNat_decZero ⟨6, by decide⟩ rfl)
    (fun _ _ => subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _)))
    (fun _ _ => subExecNat_incContinue_eq (d := 1) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .parameter ⟨_, _, _, _, _, _, _, _, _⟩ _)))

theorem registerNode_49_runs (np t w d h pl : ℕ) :
    let code := if pl = 0 then Cantor.pair 0 np else pl - 1
  let np' := if pl = 0 then np + 1 else np
  SubExecNat registerNode_49 (Berkeley_279.Search.registers np t w 0 d h 0 0 pl) .norm
    (Berkeley_279.Search.registers np' t w (Cantor.unpairLeft code) d h 0 0 (Cantor.unpairRight code)) := by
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

theorem registerNode_51_runs (np t a d h s2 pl : ℕ) (w s1 : ℕ) :
    SubExecNat registerNode_51 (Berkeley_279.Search.registers np t w a d h s1 s2 pl) .norm
      (Berkeley_279.Search.registers np t 0 a d h (s1 + w) s2 pl) :=
  subExecNat_countdown (fun n acc => Berkeley_279.Search.registers np t n a d h acc s2 pl) w s1
    (fun _ => subExecNat_decZero ⟨2, by decide⟩ rfl)
    (fun _ _ => subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .stack ⟨_, _, _, _, _, _, _, _, _⟩ _)))
    (fun _ _ => subExecNat_incContinue_eq (d := 1) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _)))

theorem registerNode_54_runs (np w a d h s2 pl : ℕ) (t s1 : ℕ) :
    SubExecNat registerNode_54 (Berkeley_279.Search.registers np t w a d h s1 s2 pl) .norm
      (Berkeley_279.Search.registers np 0 w a d h (s1 + t) s2 pl) :=
  subExecNat_countdown (fun n acc => Berkeley_279.Search.registers np n w a d h acc s2 pl) t s1
    (fun _ => subExecNat_decZero ⟨1, by decide⟩ rfl)
    (fun _ _ => subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _)))
    (fun _ _ => subExecNat_incContinue_eq (d := 1) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _)))

theorem registerNode_56_step_succ (np t w ar d h c s2 pl : ℕ) :
    SubExecNat registerNode_56 (Berkeley_279.Search.registers np t w ar d h (c + 1) s2 pl) (.cont 1)
      (Berkeley_279.Search.registers np t w ar d h c (s2 + 1) pl) :=
  subExecNat_nodeLeftCont (by decide)
    (subExecNat_nodeLeftCont (by decide) (registerNode_16_succ np t w ar d h c s2 pl))

theorem registerNode_56_zero_zero (np w ar d h k pl : ℕ) :
    SubExecNat registerNode_56 (Berkeley_279.Search.registers np 0 w ar d h 0 k pl) (.contBrk 1)
      (Berkeley_279.Search.registers np 0 w ar d h 0 k pl) := by
  have h54 := registerNode_54_runs np w ar d h k pl 0 0
  rw [Nat.add_zero] at h54
  have h55 : SubExecNat registerNode_55 (Berkeley_279.Search.registers np 0 w ar d h 0 k pl) .norm
      (Berkeley_279.Search.registers np 0 w ar d h 0 k pl) :=
    subExecNat_nodeSeqNorm (registerNode_16_zero np 0 w ar d h k pl) h54
  exact subExecNat_nodeSeqContBrkEsc h55 (subExecNat_decCont1_zero ⟨6, by decide⟩ rfl)

theorem registerNode_57_drain (np w ar d h pl : ℕ) :
    ∀ s1 t k r_end,
      SubExecNat registerNode_56 (Berkeley_279.Search.registers np 0 w ar d h (t + s1) (k + s1) pl) (.contBrk 1) r_end →
      SubExecNat registerNode_57 (Berkeley_279.Search.registers np t w ar d h s1 k pl) .norm r_end := by
  intro s1; induction s1 with
  | zero =>
    intro t k r_end h56_end
    simp only [Nat.add_zero] at h56_end
    have hinc1 : SubExecNat registerNode_52 (Berkeley_279.Search.registers np t w ar d h 0 k pl) .norm
        (Berkeley_279.Search.registers np (t + 1) w ar d h 0 k pl) :=
      subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have h54 := registerNode_54_runs np w ar d h k pl (t + 1) 0
    rw [Nat.zero_add] at h54
    have h55 : SubExecNat registerNode_55 (Berkeley_279.Search.registers np (t + 1) w ar d h 0 k pl) .norm
        (Berkeley_279.Search.registers np 0 w ar d h (t + 1) k pl) :=
      subExecNat_nodeSeqNorm (registerNode_16_zero np (t + 1) w ar d h k pl) h54
    have hdec6 : SubExecNat registerNode_38 (Berkeley_279.Search.registers np 0 w ar d h (t + 1) k pl) (.cont 1)
        (Berkeley_279.Search.registers np 0 w ar d h t k pl) :=
      subExecNat_decCont1_succ_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    exact subExecNat_nodeSeqContBrk1 hinc1 (subExecNat_nodeSeqContLoop h55 hdec6 h56_end)
  | succ m ih =>
    intro t k r_end h56_end
    have hinc1 : SubExecNat registerNode_52 (Berkeley_279.Search.registers np t w ar d h (m + 1) k pl) .norm
        (Berkeley_279.Search.registers np (t + 1) w ar d h (m + 1) k pl) :=
      subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have h56s := registerNode_56_step_succ np (t + 1) w ar d h m k pl
    have ih' := ih (t + 1) (k + 1) r_end
      (by
        rw [show t + 1 + m = t + (m + 1) by omega,
          show k + 1 + m = k + (m + 1) by omega]; exact h56_end)
    exact subExecNat_nodeSeqContLoop hinc1 h56s ih'

/-- `PAIR_CORE_5` (`registerNode_57`): `(t, s1, s2) → (0, 0, s2 + Cantor.pair t s1)`. -/
theorem registerNode_57_runs (np w ar d h pl : ℕ) (t s1 k : ℕ) :
    SubExecNat registerNode_57 (Berkeley_279.Search.registers np t w ar d h s1 k pl) .norm
      (Berkeley_279.Search.registers np 0 w ar d h 0 (k + Cantor.pair t s1) pl) := by
  have hloop : ∀ S t0 s10 k0 : ℕ, t0 + s10 = S →
      SubExecNat registerNode_57 (Berkeley_279.Search.registers np t0 w ar d h s10 k0 pl) .norm
        (Berkeley_279.Search.registers np 0 w ar d h 0 (k0 + Cantor.pair t0 s10) pl) := by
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
      have hinc1 : SubExecNat registerNode_52 (Berkeley_279.Search.registers np t0 w ar d h s10 k0 pl) .norm
          (Berkeley_279.Search.registers np (t0 + 1) w ar d h s10 k0 pl) :=
        subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _))
      -- Lift the diagonal drain directly on `registerNode_57` via `registerNode_57_step_diag`, since
      -- `(0, m + 1, k0 + s10)` loops `.cont 1` back to `registerNode_57` rather than breaking.
      have hstep_to_next : ∀ c t_c k_c, t_c + c = m + 1 →
          SubExecNat registerNode_57 (Berkeley_279.Search.registers np 0 w ar d h m (k_c + c + 1) pl) .norm
            (Berkeley_279.Search.registers np 0 w ar d h 0 (k0 + Cantor.pair t0 s10) pl) →
          SubExecNat registerNode_57 (Berkeley_279.Search.registers np t_c w ar d h c k_c pl) .norm
            (Berkeley_279.Search.registers np 0 w ar d h 0 (k0 + Cantor.pair t0 s10) pl) := by
        intro c; induction c with
        | zero =>
          intro t_c k_c htc hnx
          simp only [Nat.add_zero] at htc hnx
          have hi := subExecNat_inc_eq (r := ⟨1, by decide⟩)
            ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .top ⟨np, t_c, w, ar, d, h, 0, k_c, pl⟩ (t_c + 1)))
          have h54 := registerNode_54_runs np w ar d h k_c pl (t_c + 1) 0
          rw [Nat.zero_add] at h54
          have h55 : SubExecNat registerNode_55 (Berkeley_279.Search.registers np (t_c + 1) w ar d h 0 k_c pl) .norm
              (Berkeley_279.Search.registers np 0 w ar d h (t_c + 1) k_c pl) :=
            subExecNat_nodeSeqNorm (registerNode_16_zero np (t_c + 1) w ar d h k_c pl) h54
          have hdec6 : SubExecNat registerNode_38 (Berkeley_279.Search.registers np 0 w ar d h (t_c + 1) k_c pl) (.cont 1)
              (Berkeley_279.Search.registers np 0 w ar d h t_c k_c pl) :=
            subExecNat_decCont1_succ_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))
          have h56s : SubExecNat registerNode_56 (Berkeley_279.Search.registers np 0 w ar d h t_c k_c pl) (.cont 1)
              (Berkeley_279.Search.registers np 0 w ar d h m (k_c + 1) pl) := by
            rw [htc]; exact registerNode_56_step_succ np 0 w ar d h m k_c pl
          exact subExecNat_nodeSeqContLoop hi (subExecNat_nodeSeqContLoop h55 hdec6 h56s) hnx
        | succ c' ihc =>
          intro t_c k_c htc hnx
          have hi := subExecNat_inc_eq (r := ⟨1, by decide⟩)
            ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .top ⟨np, t_c, w, ar, d, h, (c' + 1), k_c, pl⟩ (t_c + 1)))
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

theorem registerNode_59_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_59 (Berkeley_279.Search.registers np t w a d h 0 0 pl) .norm
      (Berkeley_279.Search.registers np 0 (Cantor.pair t w) a d h 0 0 pl) := by
  have h51 := registerNode_51_runs np t a d h 0 pl w 0
  have h57 := registerNode_57_runs np 0 a d h pl t w 0
  have h25 := registerNode_25_runs np 0 a d h 0 pl 0 (Cantor.pair t w)
  simp only [Nat.zero_add] at h51 h57 h25
  exact subExecNat_nodeSeqNorm h51 (subExecNat_nodeSeqNorm h57 h25)

theorem registerNode_61_runs (np w a d pl : ℕ) (t h s1 : ℕ) :
    SubExecNat registerNode_61 (Berkeley_279.Search.registers np t w a d h s1 0 pl) .norm
      (Berkeley_279.Search.registers np (t + h) w a d 0 (s1 + h) 0 pl) := by
  change SubExecNat (.node 3 registerNode_0 registerNode_60) _ _ _
  simpa only [Nat.zero_add, Nat.add_zero] using
    subExecNat_countdown (n := 3) (l := registerNode_0) (r := registerNode_60)
      (fun n acc => Berkeley_279.Search.registers np (t + acc) w a d n (s1 + acc) 0 pl) h 0
      (fun _ => subExecNat_decZero ⟨5, by decide⟩ rfl)
      (fun _ _ => subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .hypothesis ⟨_, _, _, _, _, _, _, _, _⟩ _)))
      (fun _ _ => subExecNat_nodeSeqContEsc
        (subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _)))
        (subExecNat_incContinue_eq (d := 2) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))))

theorem registerNode_62_runs (np t w a d h s1 pl : ℕ) :
    SubExecNat registerNode_62 (Berkeley_279.Search.registers np t w a d h s1 0 pl) .norm
      (Berkeley_279.Search.registers np (t + h) w a d (s1 + h) 0 0 pl) := by
  have h61 := registerNode_61_runs np w a d pl t h s1
  have h28 := registerNode_28_runs np (t + h) w a d pl 0 (s1 + h) 0
  rw [Nat.zero_add] at h28
  exact subExecNat_nodeSeqNorm h61 h28

theorem registerNode_63_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_63 (Berkeley_279.Search.registers np t w a d h 0 0 pl) .norm
      (Berkeley_279.Search.registers np h (Cantor.pair t w) a d h 0 0 pl) := by
  have h59 := registerNode_59_runs np t w a d h pl
  have h62 := registerNode_62_runs np 0 (Cantor.pair t w) a d h 0 pl
  simp only [Nat.zero_add] at h62
  exact subExecNat_nodeSeqNorm h59 h62

theorem registerNode_65_runs (np w a h pl : ℕ) (t d s1 : ℕ) :
    SubExecNat registerNode_65 (Berkeley_279.Search.registers np t w a d h s1 0 pl) .norm
      (Berkeley_279.Search.registers np (t + d) w a 0 h (s1 + d) 0 pl) := by
  change SubExecNat (.node 3 registerNode_64 registerNode_60) _ _ _
  simpa only [Nat.zero_add, Nat.add_zero] using
    subExecNat_countdown (n := 3) (l := registerNode_64) (r := registerNode_60)
      (fun n acc => Berkeley_279.Search.registers np (t + acc) w a n h (s1 + acc) 0 pl) d 0
      (fun _ => subExecNat_decZero ⟨4, by decide⟩ rfl)
      (fun _ _ => subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .depth ⟨_, _, _, _, _, _, _, _, _⟩ _)))
      (fun _ _ => subExecNat_nodeSeqContEsc
        (subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _)))
        (subExecNat_incContinue_eq (d := 2) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))))

theorem registerNode_67_runs (np t w a h s2 pl : ℕ) (d s1 : ℕ) :
    SubExecNat registerNode_67 (Berkeley_279.Search.registers np t w a d h s1 s2 pl) .norm
      (Berkeley_279.Search.registers np t w a (d + s1) h 0 s2 pl) :=
  subExecNat_countdown (fun n acc => Berkeley_279.Search.registers np t w a acc h n s2 pl) s1 d
    (fun _ => subExecNat_decZero ⟨6, by decide⟩ rfl)
    (fun _ _ => subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _)))
    (fun _ _ => subExecNat_incContinue_eq (d := 1) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .depth ⟨_, _, _, _, _, _, _, _, _⟩ _)))

theorem registerNode_69_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_69 (Berkeley_279.Search.registers np t w a d h 0 0 pl) .norm
      (Berkeley_279.Search.registers np d (Cantor.pair t w) a d h 0 0 pl) := by
  have h59 := registerNode_59_runs np t w a d h pl
  have h65 := registerNode_65_runs np (Cantor.pair t w) a h pl 0 d 0
  have h67 := registerNode_67_runs np d (Cantor.pair t w) a h 0 pl 0 d
  simp only [Nat.zero_add] at h65 h67
  exact subExecNat_nodeSeqNorm h59 (subExecNat_nodeSeqNorm h65 h67)

theorem registerNode_71_runs (np w a d h s2 pl : ℕ) (t : ℕ) :
    SubExecNat registerNode_71 (Berkeley_279.Search.registers np t w a d h 0 s2 pl) .norm
      (Berkeley_279.Search.registers np (t + 4) w a d h 0 s2 pl) := by
  have inc (v : Nat) : SubExecNat registerNode_52 (Berkeley_279.Search.registers np v w a d h 0 s2 pl) .norm
      (Berkeley_279.Search.registers np (v + 1) w a d h 0 s2 pl) :=
    subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _))
  exact subExecNat_nodeSeqNorm (subExecNat_nodeSeqNorm (inc t) (inc (t + 1)))
    (subExecNat_nodeSeqNorm (inc (t + 2)) (inc (t + 3)))

theorem registerNode_73_runs (np w a d h pl : ℕ) (m t : ℕ) :
    SubExecNat registerNode_73 (Berkeley_279.Search.registers np t w a d h 0 m pl) (.contBrk 1)
      (Berkeley_279.Search.registers np (t + 4 * (m + 1)) w a d h 0 0 pl) := by
  induction m generalizing t with
  | zero =>
    have h71 := registerNode_71_runs np w a d h 0 pl t
    exact subExecNat_nodeSeqContBrkEsc h71 (subExecNat_decCont1_zero ⟨7, by decide⟩ rfl)
  | succ m' ih =>
    have h71 := registerNode_71_runs np w a d h (m' + 1) pl t
    have hdec7 : SubExecNat registerNode_72 (Berkeley_279.Search.registers np (t + 4) w a d h 0 (m' + 1) pl) (.cont 1)
        (Berkeley_279.Search.registers np (t + 4) w a d h 0 m' pl) :=
      subExecNat_decCont1_succ_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₂ ⟨_, _, _, _, _, _, _, _, _⟩ _))
    have ih' := ih (t + 4)
    rw [show t + 4 + 4 * (m' + 1) = t + 4 * (m' + 1 + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop h71 hdec7 ih'

theorem registerNode_75_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_75 (Berkeley_279.Search.registers np t w a d h 0 0 pl) .norm
      (Berkeley_279.Search.registers np (cI (Cantor.unpairLeft w) t) (Cantor.unpairRight w) a d h 0 0 pl) := by
  have h26 := registerNode_26_runs np t w a d h pl
  have h57 := registerNode_57_runs np (Cantor.unpairRight w) a d h pl t (Cantor.unpairLeft w) 0
  have h73 := registerNode_73_runs np (Cantor.unpairRight w) a d h pl (Cantor.pair t (Cantor.unpairLeft w)) 0
  simp only [Nat.zero_add] at h57 h73
  have hci : 4 * (Cantor.pair t (Cantor.unpairLeft w) + 1) = cI (Cantor.unpairLeft w) t := by unfold cI; omega
  rw [hci] at h73
  exact subExecNat_nodeSeqNorm h26 (subExecNat_nodeSeqContBrk1 h57 h73)

theorem registerNode_79_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_79 (Berkeley_279.Search.registers np t w a d h 0 0 pl) .norm
      (Berkeley_279.Search.registers np t w a d (h + Cantor.unpairLeft pl) 0 0 (Cantor.unpairRight pl)) :=
  subExecNat_nodeSeqNorm (registerNode_45_runs np t w a d h pl)
    (registerNode_28_runs np t w a d (Cantor.unpairRight pl) h (Cantor.unpairLeft pl) 0)

theorem registerNode_86_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_86 (Berkeley_279.Search.registers np t w a d h 0 0 pl) .norm
      (Berkeley_279.Search.registers np (cI t (d + Cantor.unpairLeft pl)) w a (d + Cantor.unpairLeft pl) h 0 0 (Cantor.unpairRight pl)) := by
  have h45 := registerNode_45_runs np t w a d h pl
  have h67 := registerNode_67_runs np t w a h 0 (Cantor.unpairRight pl) d (Cantor.unpairLeft pl)
  have h69 := registerNode_69_runs np t w a (d + Cantor.unpairLeft pl) h (Cantor.unpairRight pl)
  have h76 := registerNode_75_runs np (d + Cantor.unpairLeft pl) (Cantor.pair t w) a (d + Cantor.unpairLeft pl) h (Cantor.unpairRight pl)
  simp only [Cantor.unpairLeft_pair, Cantor.unpairRight_pair] at h76
  exact subExecNat_nodeSeqNorm (subExecNat_nodeSeqNorm h45 h67) (subExecNat_nodeSeqNorm h69 h76)

theorem registerNode_81_runs (np w d h pl : ℕ) (t a s1 : ℕ) :
    SubExecNat registerNode_81 (Berkeley_279.Search.registers np t w a d h s1 0 pl) .norm
      (Berkeley_279.Search.registers np (t + a) w 0 d h (s1 + a) 0 pl) := by
  change SubExecNat (.node 3 registerNode_50 registerNode_60) _ _ _
  simpa only [Nat.zero_add, Nat.add_zero] using
    subExecNat_countdown (n := 3) (l := registerNode_50) (r := registerNode_60)
      (fun n acc => Berkeley_279.Search.registers np (t + acc) w n d h (s1 + acc) 0 pl) a 0
      (fun _ => subExecNat_decZero ⟨3, by decide⟩ rfl)
      (fun _ _ => subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .parameter ⟨_, _, _, _, _, _, _, _, _⟩ _)))
      (fun _ _ => subExecNat_nodeSeqContEsc
        (subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _)))
        (subExecNat_incContinue_eq (d := 2) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))))

theorem registerNode_83_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_83 (Berkeley_279.Search.registers np t w a d h 0 0 pl) .norm
      (Berkeley_279.Search.registers np a (Cantor.pair t w) a d h 0 0 pl) := by
  have h59 := registerNode_59_runs np t w a d h pl
  have h82 := registerNode_81_runs np (Cantor.pair t w) d h pl 0 a 0
  have h47 := registerNode_47_runs np a (Cantor.pair t w) d h 0 pl 0 a
  simp only [Nat.zero_add] at h82 h47
  exact subExecNat_nodeSeqNorm h59 (subExecNat_nodeSeqNorm h82 h47)

theorem registerNode_141_runs (np t w d h pl : ℕ) (a s1 s2 : ℕ) :
    SubExecNat registerNode_141 (Berkeley_279.Search.registers np t w a d h s1 s2 pl) .norm
      (Berkeley_279.Search.registers np t w 0 d h (s1 + a) (s2 + a) pl) := by
  change SubExecNat (.node 3 registerNode_50 registerNode_140) _ _ _
  simpa only [Nat.zero_add, Nat.add_zero] using
    subExecNat_countdown (n := 3) (l := registerNode_50) (r := registerNode_140)
      (fun n acc => Berkeley_279.Search.registers np t w n d h (s1 + acc) (s2 + acc) pl) a 0
      (fun _ => subExecNat_decZero ⟨3, by decide⟩ rfl)
      (fun _ _ => subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .parameter ⟨_, _, _, _, _, _, _, _, _⟩ _)))
      (fun _ _ => subExecNat_nodeSeqContEsc
        (subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₂ ⟨_, _, _, _, _, _, _, _, _⟩ _)))
        (subExecNat_incContinue_eq (d := 2) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨_, _, _, _, _, _, _, _, _⟩ _))))

theorem registerNode_144_runs (np t w a d h s1 s2 pl : ℕ) :
    SubExecNat registerNode_144 (Berkeley_279.Search.registers np t w a d h s1 s2 pl) .norm
      (Berkeley_279.Search.registers np (if h = s1 then 0 else t) w a d 0 0 s2 pl) := by
  by_cases heq : h = s1
  · rw [ite_eq_left heq]
    have h11 := (registerNode_11_runs np t w a d h s1 s2 pl).1 heq
    have hclr : SubExecNat registerNode_143 (Berkeley_279.Search.registers np t w a d 0 0 s2 pl) .norm
        (Berkeley_279.Search.registers np 0 w a d 0 0 s2 pl) :=
      subExecNat_clrDec_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _))
    exact subExecNat_nodeSeqNorm h11 hclr
  · rw [ite_eq_right heq]
    exact subExecNat_nodeLeftBrk1 ((registerNode_11_runs np t w a d h s1 s2 pl).2 heq)

theorem registerNode_146_runs (np t w a s1 s2 pl : ℕ) (h d : ℕ) :
    SubExecNat registerNode_146 (Berkeley_279.Search.registers np t w a d h s1 s2 pl) .norm
      (Berkeley_279.Search.registers np t w a 0 (h + d) s1 s2 pl) :=
  subExecNat_countdown (fun n acc => Berkeley_279.Search.registers np t w a n acc s1 s2 pl) d h
    (fun _ => subExecNat_decZero ⟨4, by decide⟩ rfl)
    (fun _ _ => subExecNat_decSucc_eq rfl ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .depth ⟨_, _, _, _, _, _, _, _, _⟩ _)))
    (fun _ _ => subExecNat_incContinue_eq (d := 1) ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .hypothesis ⟨_, _, _, _, _, _, _, _, _⟩ _)))

theorem registerNode_148_runs (np t w d h a pl : ℕ) :
    SubExecNat registerNode_148 (Berkeley_279.Search.registers np t w 0 d h a a pl)
      (if a = d then .norm else .brk 1)
      (Berkeley_279.Search.registers np (if a = h then 0 else t) w 0 0 0 0 0 pl) := by
  have h141a := registerNode_144_runs np t w 0 d h a a pl
  have h19 := registerNode_19_runs np (if h = a then 0 else t) w 0 d 0 pl 0 a
  have h143 := registerNode_146_runs np (if h = a then 0 else t) w 0 a 0 pl 0 d
  simp only [Nat.zero_add] at h19 h143
  have h141 : SubExecNat registerNode_145 (Berkeley_279.Search.registers np t w 0 d h a a pl) .norm
      (Berkeley_279.Search.registers np (if h = a then 0 else t) w 0 d 0 a 0 pl) :=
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


end Berkeley_279.Search
