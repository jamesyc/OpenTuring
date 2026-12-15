/- Adapted from Cryptids Zf173 CEnumSimArith at the pinned vendor revision.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see the vendor licenses.
-/
module
public import Berkeley_279.Search.ArithmeticCopy
public import Berkeley_279.Search.TreeResolution

@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Berkeley_279.Search.ArithmeticTree
open OpenTuring.FirstOrder
open OpenTuring.Calculus.CGB2
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.RegisterMachine (ProgramTree DAGPrim)
open OpenTuring.RegisterMachine.ModelTree
open OpenTuring.Arithmetic.Model
open Berkeley_279.Search.TreeData

section RecordDAGA
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

-- `registerNode_36 .. registerNode_50`: pop/fetch next proof-word code from `(np, pl)` to `(a, pl')`
theorem dagNd_36_runsA (t w a d h pl : A) :
    ∀ np s1 s2 : A, SubExecA registerDAG (fun _ => .halt) A registerNode_36 (registers np t w a d h s1 s2 pl) .norm
      (registers (zeroA A) t w a d h (addA A s1 np) (addA A s2 np) pl) := by
  intro np s1 s2
  convert subExecA_copyTwo hPA ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨6, by decide⟩
      (by decide) (by decide) (by decide) (registers np t w a d h s1 s2 pl) using 1
  · rfl
  · funext reg
    match reg with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
    | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

theorem dagNd_39_runsA (t w a d h s2 pl : A) :
    ∀ np s1 : A, SubExecA registerDAG (fun _ => .halt) A registerNode_39 (registers np t w a d h s1 s2 pl) (.contBrk 1)
      (registers (succA A (addA A np s1)) t w a d h (zeroA A) s2 pl) := by
  intro np s1 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun s1 => ∀ np : A, SubReachesRegsA A k₀ tgt
      (registers np t w a d h s1 s2 pl)
      (registers (succA A (addA A np s1)) t w a d h (zeroA A) s2 pl))) (arguments 0)) := by
    refine FiniteDefinable.all (pa_definable_of_pair hPA ?_)
    exact subReaches_registers_defined hPA k₀ tgt
      (pa_definableFun1_cSnd hPA) (FiniteDefinableFunction.const t) (FiniteDefinableFunction.const w)
      (FiniteDefinableFunction.const a) (FiniteDefinableFunction.const d) (FiniteDefinableFunction.const h)
      (pa_definableFun1_cFst hPA) (FiniteDefinableFunction.const s2) (FiniteDefinableFunction.const pl)
      (definable_succ.comp (definable_add.app₂ (pa_definableFun1_cSnd hPA)
        (pa_definableFun1_cFst hPA)))
      (FiniteDefinableFunction.const t) (FiniteDefinableFunction.const w) (FiniteDefinableFunction.const a)
      (FiniteDefinableFunction.const d) (FiniteDefinableFunction.const h)
      (FiniteDefinableFunction.const (zeroA A)) (FiniteDefinableFunction.const s2) (FiniteDefinableFunction.const pl)
  refine (pa_induction hPA (P := fun s1 => ∀ np : A, SubReachesRegsA A k₀ tgt
      (registers np t w a d h s1 s2 pl)
      (registers (succA A (addA A np s1)) t w a d h (zeroA A) s2 pl)) hP ?_ ?_) s1 np
  · intro np'
    rw [(basicLaws_of_model hPA).add_zero]
    have hinc0 : SubExecA registerDAG (fun _ => .halt) A registerNode_37 (registers np' t w a d h (zeroA A) s2 pl) .norm
        (registers (succA A np') t w a d h (zeroA A) s2 pl) := by
      dsimp only [Berkeley_279.Search.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .candidate ⟨np', t, w, a, d, h, (zeroA A), s2, pl⟩ (succA A np'))]
      exact subExecA_inc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA ⟨0, by decide⟩ _
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeSeqContBrkEsc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA hinc0 (subExecA_decCont1_zero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (resolved := registerDAG_instruction id) hPA ⟨6, by decide⟩ rfl))
      hsub hloc htgt
  · intro m ih np'
    have hinc0 : SubExecA registerDAG (fun _ => .halt) A registerNode_37 (registers np' t w a d h (succA A m) s2 pl) .norm
        (registers (succA A np') t w a d h (succA A m) s2 pl) := by
      dsimp only [Berkeley_279.Search.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .candidate ⟨np', t, w, a, d, h, (succA A m), s2, pl⟩ (succA A np'))]
      exact subExecA_inc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA ⟨0, by decide⟩ _
    have hdec6 : SubExecA registerDAG (fun _ => .halt) A registerNode_38 (registers (succA A np') t w a d h (succA A m) s2 pl) (.cont 1)
        (registers (succA A np') t w a d h m s2 pl) := by
      dsimp only [Berkeley_279.Search.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨(succA A np'), t, w, a, d, h, (succA A m), s2, pl⟩ m)]
      exact subExecA_decCont1_succ (root := registerDAG) (wellFormed := registerDAG_wellFormed) (resolved := registerDAG_instruction id) hPA rfl
    have ih' := ih (succA A np')
    rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ] at ih'
    exact subReachesRegsA_trans hPA
      (subReachesRegsA_nodeLoop hPA hinc0 hdec6 hsub hloc) ih'

open Classical in
theorem dagNd_41_runsA (np t w a d h pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_41 (registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (registers (if pl = zeroA A then succA A np else np) t w a d h (zeroA A) (if pl = zeroA A then np else zeroA A)
        (if pl = zeroA A then zeroA A else subA A pl (ofNatA A 1))) := by
  rcases pa_cases hPA pl with rfl | ⟨p, rfl⟩
  · simp only [↓reduceIte]
    have h32 : SubExecA registerDAG (fun _ => .halt) A registerNode_32 (registers np t w a d h (zeroA A) (zeroA A) (zeroA A)) .norm
        (registers np t w a d h (zeroA A) (zeroA A) (zeroA A)) :=
      subExecA_nodeLeftBrk1 (root := registerDAG) (subExecA_decZero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA ⟨8, by decide⟩ rfl)
    have h36 := dagNd_36_runsA hPA t w a d h (zeroA A) np (zeroA A) (zeroA A)
    simp only [pa_zero_add hPA] at h36
    have h39 := dagNd_39_runsA hPA t w a d h np (zeroA A) (zeroA A) np
    simp only [pa_zero_add hPA] at h39
    exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h32 (subExecA_nodeSeqContBrk1 (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h36 h39)
  · have hsub_one : subA A (succA A p) (ofNatA A 1) = p := by
      apply pa_sub_eq_of_add_eq hPA
      rw [show ofNatA A 1 = succA A (zeroA A) from rfl, pa_add_comm hPA (succA A (zeroA A)) p,
        (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]
    simp only [(basicLaws_of_model hPA).succ_ne_zero p, ↓reduceIte, hsub_one]
    have hdec : SubExecA registerDAG (fun _ => .halt) A registerNode_31 (registers np t w a d h (zeroA A) (zeroA A) (succA A p)) .norm
        (registers np t w a d h (zeroA A) (zeroA A) p) := by
      dsimp only [Berkeley_279.Search.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .pending ⟨np, t, w, a, d, h, (zeroA A), (zeroA A), (succA A p)⟩ p)]
      exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
    exact subExecA_nodeLeftBrk1 (root := registerDAG) (subExecA_nodeSeqBrk (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (by decide) hdec
      (subExecA_breakTo (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA 1 _))

theorem dagNd_42_zeroA (np t w a d h s1 s2 : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_42 (registers np t w a d h s1 s2 (zeroA A)) .norm
      (registers np t w a d h s1 s2 (zeroA A)) :=
  subExecA_nodeLeftBrk1 (root := registerDAG) (subExecA_decZero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA ⟨8, by decide⟩ rfl)

theorem dagNd_42_diagA (np t w a d h pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_42 (registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (registers np t w a d h (fstC A pl) (sndC A pl) (zeroA A)) := by
  refine OpenTuring.RegisterMachine.ModelTree.Loops.unpair
    (root := registerDAG) (fallback := fun _ => .halt) (size := 6)
    (l := registerNode_31) (r := registerNode_22) hPA registerDAG_wellFormed
    (fun n x y => registers np t w a d h x y n) ?_ ?_ ?_ ?_ ?_ pl
  · intro f g u hf hg hu reg
    match reg with
    | ⟨8, _⟩ => exact hf
    | ⟨6, _⟩ => exact hg
    | ⟨7, _⟩ => exact hu
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => exact .const _
  · intro x y
    exact dagNd_42_zeroA hPA np t w a d h x y
  · intro n x y
    dsimp only [registers]
    rw [← Registers.assembleTotal_set registerPlacement registerPlacement_covers
      .pending ⟨np, t, w, a, d, h, x, y, succA A n⟩ n]
    exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
  · intro n y
    exact dagNd_22_step_zeroA hPA np t w a d h y n
  · intro n x y
    exact dagNd_22_step_succA hPA np t w a d h x y n

theorem dagNd_44_runsA (np t w a d h s1 : A) :
    ∀ pl s2 : A, SubExecA registerDAG (fun _ => .halt) A registerNode_44 (registers np t w a d h s1 s2 pl) .norm
      (registers np t w a d h s1 (zeroA A) (addA A pl s2)) := by
  intro pl s2
  convert subExecA_transfer hPA ⟨7, by decide⟩ ⟨8, by decide⟩ (by decide)
      (registers np t w a d h s1 s2 pl) using 1
  · rfl
  · funext reg
    match reg with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
    | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

theorem dagNd_45_runsA (np t w a d h pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_45 (registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (registers np t w a d h (fstC A pl) (zeroA A) (sndC A pl)) := by
  have h43 := dagNd_42_diagA hPA np t w a d h pl
  have h45 := dagNd_44_runsA hPA np t w a d h (fstC A pl) (zeroA A) (sndC A pl)
  rw [pa_zero_add hPA] at h45
  exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h43 h45

theorem dagNd_47_runsA (np t w d h s2 pl : A) :
    ∀ a s1 : A, SubExecA registerDAG (fun _ => .halt) A registerNode_47 (registers np t w a d h s1 s2 pl) .norm
      (registers np t w (addA A a s1) d h (zeroA A) s2 pl) := by
  intro a s1
  convert subExecA_transfer hPA ⟨6, by decide⟩ ⟨3, by decide⟩ (by decide)
      (registers np t w a d h s1 s2 pl) using 1
  · rfl
  · funext reg
    match reg with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
    | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

open Classical in
theorem dagNd_49_runsA (np t w d h pl : A) :
    let code := if pl = zeroA A then pairC A (zeroA A) np else subA A pl (ofNatA A 1)
    let np' := if pl = zeroA A then succA A np else np
    SubExecA registerDAG (fun _ => .halt) A registerNode_49 (registers np t w (zeroA A) d h (zeroA A) (zeroA A) pl) .norm
      (registers np' t w (fstC A code) d h (zeroA A) (zeroA A) (sndC A code)) := by
  intro code np'
  have decodedLength := dagNd_41_runsA hPA np t w (zeroA A) d h pl
  by_cases empty : pl = zeroA A
  · subst pl
    simp only [↓reduceIte] at decodedLength
    have zeroLeft := dagNd_42_zeroA hPA (succA A np) t w (zeroA A) d h (zeroA A) np
    have transfer := dagNd_44_runsA hPA (succA A np) t w (zeroA A) d h (zeroA A) (zeroA A) np
    have intoAccumulator := dagNd_47_runsA hPA (succA A np) t w d h (zeroA A) np (zeroA A) (zeroA A)
    rw [pa_zero_add hPA] at transfer
    rw [(basicLaws_of_model hPA).add_zero] at intoAccumulator
    simp only [code, np', ↓reduceIte, pa_fstC_pairC hPA, pa_sndC_pairC hPA]
    exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA decodedLength
      (subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA zeroLeft transfer) intoAccumulator)
  · simp only [empty, ↓reduceIte] at decodedLength
    let raw := subA A pl (ofNatA A 1)
    have unpair := dagNd_45_runsA hPA np t w (zeroA A) d h raw
    have intoAccumulator := dagNd_47_runsA hPA np t w d h (zeroA A) (sndC A raw) (zeroA A) (fstC A raw)
    rw [pa_zero_add hPA] at intoAccumulator
    simp only [code, np', empty, ↓reduceIte]
    exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA decodedLength (subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA unpair intoAccumulator)


end RecordDAGA

end Berkeley_279.Search.ArithmeticTree
