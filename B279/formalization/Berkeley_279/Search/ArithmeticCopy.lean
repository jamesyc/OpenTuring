/- Adapted from Cryptids Zf173 CEnumSimArith at the pinned vendor revision.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see the vendor licenses.
-/
module
public import OpenTuring.RegisterMachine.ModelTree.Cantor
public import Berkeley_279.Search.TreeData
public import Berkeley_279.Search.RegisterPlacement
public import OpenTuring.RegisterMachine.ModelTree
public import OpenTuring.Arithmetic.RegisterDefinability

@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Berkeley_279.Search.ArithmeticTree
open OpenTuring.FirstOrder
open OpenTuring.Calculus.CGB2
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.RegisterMachine (ProgramTree DAGPrim)
open OpenTuring.RegisterMachine.ModelReachability
open OpenTuring.RegisterMachine.ModelTree
open OpenTuring.Arithmetic.Model
open Berkeley_279.Search.TreeData

section RecordDAGA


variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in
noncomputable def mkRegsCodeA (A : Type) [L_arith.Structure A] (np t w a d h s1 s2 pl : A) : A :=
  cPairA A np (cPairA A t (cPairA A w (cPairA A a (cPairA A d (cPairA A h
    (cPairA A s1 (cPairA A s2 (cPairA A pl (zeroA A)))))))))

omit hPA in
theorem packFinA_mkRegsA (np t w a d h s1 s2 pl : A) :
    packFinA A (registers np t w a d h s1 s2 pl) = mkRegsCodeA A np t w a d h s1 s2 pl := by
  rfl

omit hPA in
def SubReachesRegsA (A : Type) [L_arith.Structure A] (k₀ tgt : Fin registerDAG.size)
    (r₀ r₁ : Fin registerCount → A) : Prop :=
  ArithRMReachesExistsCode A (registerProgram)
    (cPairA A (ofNatA A k₀.val) (packFinA A r₀))
    (cPairA A (ofNatA A tgt.val) (packFinA A r₁))

theorem subReachesRegsA_iff {k₀ tgt : Fin registerDAG.size} {r₀ r₁ : Fin registerCount → A} :
    SubReachesRegsA A k₀ tgt r₀ r₁ ↔
      ∃ len a b : A, ArithRMReaches A (registerProgram) len a b ⟨k₀, r₀⟩ ⟨tgt, r₁⟩ :=
  Loops.reach_iff (root := registerDAG) (fallback := fun _ => .halt) hPA

theorem subReachesRegsA_trans {k₀ k₁ k₂ : Fin registerDAG.size} {r₀ r₁ r₂ : Fin registerCount → A}
    (h1 : SubReachesRegsA A k₀ k₁ r₀ r₁) (h2 : SubReachesRegsA A k₁ k₂ r₁ r₂) :
    SubReachesRegsA A k₀ k₂ r₀ r₂ :=
  Loops.join (root := registerDAG) (fallback := fun _ => .halt) hPA h1 h2

theorem subReachesRegsA_of_subExecA {u : ProgramTree registerCount} {ex : ProgramTree.Exit}
    {r₀ r₁ : Fin registerCount → A} (hsub_ex : SubExecA registerDAG (fun _ => .halt) A u r₀ ex r₁)
    {pref : List Bool} {k₀ tgt : Fin registerDAG.size}
    (hsub : ProgramTree.subtree registerDAG pref = some u)
    (hloc : registerDAG.locate pref 0 = some k₀.val)
    (htgt : ProgramTree.exitTarget registerDAG pref ex = some tgt) :
    SubReachesRegsA A k₀ tgt r₀ r₁ :=
  Loops.at_exit (root := registerDAG) (fallback := fun _ => .halt) hPA hsub_ex hsub hloc htgt

/-- One complete loop iteration returns to the enclosing node's entry.
The arithmetic invariant can therefore be proved independently of tree locations. -/
theorem subReachesRegsA_nodeLoop {n : ℕ} {l r : ProgramTree registerCount}
    {r₀ r₁ r₂ : Fin registerCount → A}
    (hl : SubExecA registerDAG (fun _ => .halt) A l r₀ .norm r₁) (hr : SubExecA registerDAG (fun _ => .halt) A r r₁ (.cont 1) r₂)
    {pref : List Bool} {k₀ : Fin registerDAG.size}
    (hsub : ProgramTree.subtree registerDAG pref = some (.node n l r))
    (hloc : registerDAG.locate pref 0 = some k₀.val) :
    SubReachesRegsA A k₀ k₀ r₀ r₂ :=
  Loops.iteration (root := registerDAG) (fallback := fun _ => .halt) hPA registerDAG_wellFormed hl hr hsub hloc

/-- Reachability is definable for arbitrary finite register families. -/
theorem subReaches_defined {arity : Nat} (k₀ tgt : Fin registerDAG.size)
    {r₀ r₁ : (Fin arity → A) → Fin registerCount → A}
    (h₀ : ∀ i, FiniteDefinableFunction L_arith A (fun x => r₀ x i))
    (h₁ : ∀ i, FiniteDefinableFunction L_arith A (fun x => r₁ x i)) :
    FiniteDefinable L_arith A (fun x => SubReachesRegsA A k₀ tgt (r₀ x) (r₁ x)) :=
  Loops.reach_defined (root := registerDAG) (fallback := fun _ => .halt) hPA k₀ tgt h₀ h₁

theorem subReaches_registers_defined {arity : Nat} (k₀ tgt : Fin registerDAG.size)
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 g0 g1 g2 g3 g4 g5 g6 g7 g8 : (Fin arity → A) → A}
    (hf0 : FiniteDefinableFunction L_arith A f0) (hf1 : FiniteDefinableFunction L_arith A f1) (hf2 : FiniteDefinableFunction L_arith A f2)
    (hf3 : FiniteDefinableFunction L_arith A f3) (hf4 : FiniteDefinableFunction L_arith A f4) (hf5 : FiniteDefinableFunction L_arith A f5)
    (hf6 : FiniteDefinableFunction L_arith A f6) (hf7 : FiniteDefinableFunction L_arith A f7) (hf8 : FiniteDefinableFunction L_arith A f8)
    (hg0 : FiniteDefinableFunction L_arith A g0) (hg1 : FiniteDefinableFunction L_arith A g1) (hg2 : FiniteDefinableFunction L_arith A g2)
    (hg3 : FiniteDefinableFunction L_arith A g3) (hg4 : FiniteDefinableFunction L_arith A g4) (hg5 : FiniteDefinableFunction L_arith A g5)
    (hg6 : FiniteDefinableFunction L_arith A g6) (hg7 : FiniteDefinableFunction L_arith A g7) (hg8 : FiniteDefinableFunction L_arith A g8) :
    FiniteDefinable L_arith A (fun x => SubReachesRegsA A k₀ tgt
      (registers (f0 x) (f1 x) (f2 x) (f3 x) (f4 x) (f5 x) (f6 x) (f7 x) (f8 x))
      (registers (g0 x) (g1 x) (g2 x) (g3 x) (g4 x) (g5 x) (g6 x) (g7 x) (g8 x))) := by
  apply subReaches_defined hPA
  all_goals
    intro i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
    | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => assumption

theorem pa_sub_zero (x : A) : subA A x (zeroA A) = x :=
  pa_sub_eq_of_add_eq hPA (pa_zero_add hPA x)

/-- Transfer a counter into any distinct accumulator. The proof is uniform in
register placement and uses PA induction, so it also covers nonstandard values. -/
theorem subExecA_transfer (src dst : Fin registerCount) (different : src ≠ dst)
    (regs : Fin registerCount → A) :
    SubExecA registerDAG (fun _ => .halt) A (.node 2 (.leaf (.dec src)) (.leaf (.incContinue dst 1))) regs .norm
      (OpenTuring.Store.set (OpenTuring.Store.set regs src (zeroA A)) dst (addA A (regs dst) (regs src))) :=
  Loops.transfer (root := registerDAG) (fallback := fun _ => .halt) hPA
    registerDAG_wellFormed registerDAG_depths src dst different regs

/-- Duplicate a counter into two distinct accumulators. Only the three selected
registers vary; the invariant and finite trace construction are shared. -/
theorem subExecA_copyTwo (src dst₁ dst₂ : Fin registerCount)
    (h₁ : src ≠ dst₁) (h₂ : src ≠ dst₂) (h₃ : dst₁ ≠ dst₂)
    (regs : Fin registerCount → A) :
    SubExecA registerDAG (fun _ => .halt) A (.node 3 (.leaf (.dec src))
      (.node 2 (.leaf (.inc dst₁)) (.leaf (.incContinue dst₂ 2)))) regs .norm
      (OpenTuring.Store.set (OpenTuring.Store.set (OpenTuring.Store.set regs src (zeroA A))
        dst₁ (addA A (regs dst₁) (regs src))) dst₂ (addA A (regs dst₂) (regs src))) :=
  Loops.copyTwo (root := registerDAG) (fallback := fun _ => .halt) hPA
    registerDAG_wellFormed registerDAG_depths src dst₁ dst₂ h₁ h₂ h₃ regs

theorem dagNd_3_zeroA (np t w a d h s2 pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_3 (registers np t w a d h (zeroA A) s2 pl) .norm
      (registers np t w a d h (zeroA A) s2 pl) :=
  subExecA_nodeLeftBrk1 (root := registerDAG) (subExecA_decZero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA ⟨6, by decide⟩ rfl)

theorem dagNd_3_succA (np t w a d h v s2 pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_3 (registers np t w a d h (succA A v) s2 pl) (.cont 1)
      (registers np t w a d h v s2 pl) := by
  have hdec : SubExecA registerDAG (fun _ => .halt) A registerNode_1 (registers np t w a d h (succA A v) s2 pl) .norm
      (registers np t w a d h v s2 pl) := by
    dsimp only [Berkeley_279.Search.registers]
    rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨np, t, w, a, d, h, (succA A v), s2, pl⟩ v)]
    exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
  exact subExecA_nodeSeqContEsc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA hdec (subExecA_continueTo (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA 2 _)

theorem dagNd_5_zeroA (np t w a d h s2 pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_5 (registers np t w a d h (zeroA A) s2 pl) (.brk 1)
      (registers np t w a d h (zeroA A) s2 pl) :=
  subExecA_nodeSeqBrk (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (by decide) (dagNd_3_zeroA hPA np t w a d h s2 pl)
    (subExecA_breakTo (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA 1 _)

theorem dagNd_5_succA (np t w a d h v s2 pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_5 (registers np t w a d h (succA A v) s2 pl) (.cont 1)
      (registers np t w a d h v s2 pl) :=
  subExecA_nodeLeftCont (root := registerDAG) (by decide) (dagNd_3_succA hPA np t w a d h v s2 pl)

theorem dagNd_6_runsA (np t w a d s2 pl : A) :
    ∀ h s1 : A,
      (h = s1 → SubExecA registerDAG (fun _ => .halt) A registerNode_6 (registers np t w a d h s1 s2 pl) .norm
        (registers np t w a d (zeroA A) (zeroA A) s2 pl)) ∧
      (h ≠ s1 →
        (∃ h' : A, SubExecA registerDAG (fun _ => .halt) A registerNode_6 (registers np t w a d h s1 s2 pl) (.brk 1)
          (registers np t w a d h' (zeroA A) s2 pl)) ∨
        (∃ s1' : A, ltA A (zeroA A) s1' ∧
          SubExecA registerDAG (fun _ => .halt) A registerNode_6 (registers np t w a d h s1 s2 pl) .norm
            (registers np t w a d (zeroA A) s1' s2 pl))) := by
  intro h s1
  have hle_case : ∀ n d1 : A,
      SubExecA registerDAG (fun _ => .halt) A registerNode_6 (registers np t w a d n (addA A n d1) s2 pl) .norm
        (registers np t w a d (zeroA A) d1 s2 pl) := by
    intro n d1 pref k₀ hsub hloc tgt htgt
    rw [← subReachesRegsA_iff hPA]
    have hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun n => SubReachesRegsA A k₀ tgt
        (registers np t w a d n (addA A n d1) s2 pl)
        (registers np t w a d (zeroA A) d1 s2 pl))) (arguments 0)) :=
      subReaches_registers_defined hPA k₀ tgt
        (FiniteDefinableFunction.const np) (FiniteDefinableFunction.const t) (FiniteDefinableFunction.const w)
          (FiniteDefinableFunction.const a)
        (FiniteDefinableFunction.const d) (FiniteDefinableFunction.proj 0)
        (definable_add.app₂ (FiniteDefinableFunction.proj 0) (FiniteDefinableFunction.const d1))
        (FiniteDefinableFunction.const s2) (FiniteDefinableFunction.const pl)
        (FiniteDefinableFunction.const np) (FiniteDefinableFunction.const t) (FiniteDefinableFunction.const w)
          (FiniteDefinableFunction.const a)
        (FiniteDefinableFunction.const d) (FiniteDefinableFunction.const (zeroA A)) (FiniteDefinableFunction.const d1)
        (FiniteDefinableFunction.const s2) (FiniteDefinableFunction.const pl)
    refine (pa_induction hPA (P := fun n => SubReachesRegsA A k₀ tgt
        (registers np t w a d n (addA A n d1) s2 pl)
        (registers np t w a d (zeroA A) d1 s2 pl)) hP ?_ ?_) n
    · rw [pa_zero_add hPA]
      exact subReachesRegsA_of_subExecA hPA
        (subExecA_nodeLeftBrk1 (root := registerDAG) (subExecA_decZero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA ⟨5, by decide⟩ rfl)) hsub hloc htgt
    · intro m ih
      have hsucc_eq : addA A (succA A m) d1 = succA A (addA A m d1) := pa_succ_add hPA m d1
      have hdec5 :
        SubExecA registerDAG (fun _ => .halt) A registerNode_0 (registers np t w a d (succA A m) (addA A (succA A m) d1) s2 pl) .norm
          (registers np t w a d m (addA A (succA A m) d1) s2 pl) := by
        dsimp only [Berkeley_279.Search.registers]
        rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .hypothesis ⟨np, t, w, a, d, (succA A m), (addA A (succA A m) d1), s2, pl⟩ m)]
        exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
      have h5 : SubExecA registerDAG (fun _ => .halt) A registerNode_5 (registers np t w a d m (addA A (succA A m) d1) s2 pl) (.cont 1)
          (registers np t w a d m (addA A m d1) s2 pl) := by
        rw [hsucc_eq]
        exact dagNd_5_succA hPA np t w a d m (addA A m d1) s2 pl
      have hloop := subReachesRegsA_nodeLoop hPA hdec5 h5 hsub hloc
      exact subReachesRegsA_trans hPA hloop ih
  have hgt_case : ∀ n d1 : A,
      SubExecA registerDAG (fun _ => .halt) A registerNode_6 (registers np t w a d (addA A n (succA A d1)) n s2 pl) (.brk 1)
        (registers np t w a d d1 (zeroA A) s2 pl) := by
    intro n d1 pref k₀ hsub hloc tgt htgt
    rw [← subReachesRegsA_iff hPA]
    have hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun n => SubReachesRegsA A k₀ tgt
        (registers np t w a d (addA A n (succA A d1)) n s2 pl)
        (registers np t w a d d1 (zeroA A) s2 pl))) (arguments 0)) :=
      subReaches_registers_defined hPA k₀ tgt
        (FiniteDefinableFunction.const np) (FiniteDefinableFunction.const t) (FiniteDefinableFunction.const w)
          (FiniteDefinableFunction.const a)
        (FiniteDefinableFunction.const d)
        (definable_add.app₂ (FiniteDefinableFunction.proj 0) (FiniteDefinableFunction.const (succA A d1)))
        (FiniteDefinableFunction.proj 0) (FiniteDefinableFunction.const s2) (FiniteDefinableFunction.const pl)
        (FiniteDefinableFunction.const np) (FiniteDefinableFunction.const t) (FiniteDefinableFunction.const w)
          (FiniteDefinableFunction.const a)
        (FiniteDefinableFunction.const d) (FiniteDefinableFunction.const d1) (FiniteDefinableFunction.const (zeroA A))
        (FiniteDefinableFunction.const s2) (FiniteDefinableFunction.const pl)
    refine (pa_induction hPA (P := fun n => SubReachesRegsA A k₀ tgt
        (registers np t w a d (addA A n (succA A d1)) n s2 pl)
        (registers np t w a d d1 (zeroA A) s2 pl)) hP ?_ ?_) n
    · rw [pa_zero_add hPA]
      have hdec5 : SubExecA registerDAG (fun _ => .halt) A registerNode_0 (registers np t w a d (succA A d1) (zeroA A) s2 pl) .norm
          (registers np t w a d d1 (zeroA A) s2 pl) := by
        dsimp only [Berkeley_279.Search.registers]
        rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .hypothesis ⟨np, t, w, a, d, (succA A d1), (zeroA A), s2, pl⟩ d1)]
        exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
      exact subReachesRegsA_of_subExecA hPA
        (subExecA_nodeSeqBrk (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (by decide) hdec5 (dagNd_5_zeroA hPA np t w a d d1 s2 pl))
        hsub hloc htgt
    · intro m ih
      have hsucc_eq : addA A (succA A m) (succA A d1) = succA A (addA A m (succA A d1)) :=
        pa_succ_add hPA m (succA A d1)
      have hdec5 : SubExecA registerDAG (fun _ => .halt) A registerNode_0
          (registers np t w a d (addA A (succA A m) (succA A d1)) (succA A m) s2 pl) .norm
          (registers np t w a d (addA A m (succA A d1)) (succA A m) s2 pl) := by
        dsimp only [Berkeley_279.Search.registers]
        rw [hsucc_eq,
          ← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .hypothesis ⟨np, t, w, a, d, (succA A (addA A m (succA A d1))), (succA A m), s2, pl⟩ (addA A m (succA A d1)))]
        exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
      have h5 := dagNd_5_succA hPA np t w a d (addA A m (succA A d1)) m s2 pl
      have hloop := subReachesRegsA_nodeLoop hPA hdec5 h5 hsub hloc
      exact subReachesRegsA_trans hPA hloop ih
  constructor
  · rintro rfl
    simpa only [(basicLaws_of_model hPA).add_zero] using hle_case h (zeroA A)
  · intro hne
    rcases pa_lt_trichotomy hPA h s1 with hlt | heq | hgt
    · rcases hlt with ⟨d1, hd1⟩
      have hd1_pos : ltA A (zeroA A) (succA A d1) := (pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA d1)
      refine Or.inr ⟨succA A d1, hd1_pos, ?_⟩
      rw [← hd1]; exact hle_case h (succA A d1)
    · exact absurd heq hne
    · rcases hgt with ⟨d1, hd1⟩
      refine Or.inl ⟨d1, ?_⟩
      rw [← hd1]; exact hgt_case s1 d1

theorem dagNd_9_runsA (np t w a d s1 s2 pl : A) (h : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_9 (registers np t w a d h s1 s2 pl) .norm
      (registers np t w a d (zeroA A) s1 s2 pl) := by
  intro pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun h => SubReachesRegsA A k₀ tgt
      (registers np t w a d h s1 s2 pl) (registers np t w a d (zeroA A) s1 s2 pl))) (arguments 0)) :=
    subReaches_registers_defined hPA k₀ tgt
      (FiniteDefinableFunction.const np) (FiniteDefinableFunction.const t) (FiniteDefinableFunction.const w)
        (FiniteDefinableFunction.const a)
      (FiniteDefinableFunction.const d) (FiniteDefinableFunction.proj 0) (FiniteDefinableFunction.const s1)
      (FiniteDefinableFunction.const s2) (FiniteDefinableFunction.const pl)
      (FiniteDefinableFunction.const np) (FiniteDefinableFunction.const t) (FiniteDefinableFunction.const w)
        (FiniteDefinableFunction.const a)
      (FiniteDefinableFunction.const d) (FiniteDefinableFunction.const (zeroA A)) (FiniteDefinableFunction.const s1)
      (FiniteDefinableFunction.const s2) (FiniteDefinableFunction.const pl)
  refine (pa_induction hPA (P := fun h => SubReachesRegsA A k₀ tgt
      (registers np t w a d h s1 s2 pl) (registers np t w a d (zeroA A) s1 s2 pl)) hP ?_ ?_) h
  · exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (root := registerDAG) (subExecA_decZero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA ⟨5, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih
    have hdec5 : SubExecA registerDAG (fun _ => .halt) A registerNode_0 (registers np t w a d (succA A m) s1 s2 pl) .norm
        (registers np t w a d m s1 s2 pl) := by
      dsimp only [Berkeley_279.Search.registers]
      rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .hypothesis ⟨np, t, w, a, d, (succA A m), s1, s2, pl⟩ m)]
      exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
    have hloop := subReachesRegsA_nodeLoop hPA hdec5
      (subExecA_continueTo (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA 1 (registers np t w a d m s1 s2 pl)) hsub hloc
    exact subReachesRegsA_trans hPA hloop ih

theorem dagNd_10_runsA (np t w a d s2 pl : A) (h s1 : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_10 (registers np t w a d h s1 s2 pl) (.brk 1)
      (registers np t w a d (zeroA A) (zeroA A) s2 pl) := by
  intro pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun s1 => ∀ h : A, SubReachesRegsA A k₀ tgt
      (registers np t w a d h s1 s2 pl) (registers np t w a d (zeroA A) (zeroA A) s2 pl))) (arguments 0)) := by
    refine FiniteDefinable.all (pa_definable_of_pair hPA ?_)
    exact subReaches_registers_defined hPA k₀ tgt
      (FiniteDefinableFunction.const np) (FiniteDefinableFunction.const t) (FiniteDefinableFunction.const w)
        (FiniteDefinableFunction.const a)
      (FiniteDefinableFunction.const d) (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA)
      (FiniteDefinableFunction.const s2) (FiniteDefinableFunction.const pl)
      (FiniteDefinableFunction.const np) (FiniteDefinableFunction.const t) (FiniteDefinableFunction.const w)
        (FiniteDefinableFunction.const a)
      (FiniteDefinableFunction.const d) (FiniteDefinableFunction.const (zeroA A)) (FiniteDefinableFunction.const (zeroA A))
      (FiniteDefinableFunction.const s2) (FiniteDefinableFunction.const pl)
  refine (pa_induction hPA (P := fun s1 => ∀ h : A, SubReachesRegsA A k₀ tgt
      (registers np t w a d h s1 s2 pl) (registers np t w a d (zeroA A) (zeroA A) s2 pl)) hP ?_ ?_) s1 h
  · intro h_curr
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeSeqBrk (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (by decide) (dagNd_9_runsA hPA np t w a d (zeroA A) s2 pl h_curr)
        (dagNd_5_zeroA hPA np t w a d (zeroA A) s2 pl))
      hsub hloc htgt
  · intro m ih h_curr
    have hloop := subReachesRegsA_nodeLoop hPA
      (dagNd_9_runsA hPA np t w a d (succA A m) s2 pl h_curr)
      (dagNd_5_succA hPA np t w a d (zeroA A) m s2 pl) hsub hloc
    exact subReachesRegsA_trans hPA hloop (ih (zeroA A))

theorem dagNd_11_runsA (np t w a d h s1 s2 pl : A) :
    (h = s1 → SubExecA registerDAG (fun _ => .halt) A registerNode_11 (registers np t w a d h s1 s2 pl) .norm
      (registers np t w a d (zeroA A) (zeroA A) s2 pl)) ∧
    (h ≠ s1 → SubExecA registerDAG (fun _ => .halt) A registerNode_11 (registers np t w a d h s1 s2 pl) (.brk 1)
      (registers np t w a d (zeroA A) (zeroA A) s2 pl)) := by
  constructor
  · intro heq
    have h6 := (dagNd_6_runsA hPA np t w a d s2 pl h s1).1 heq
    have h7 : SubExecA registerDAG (fun _ => .halt) A registerNode_7 (registers np t w a d h s1 s2 pl) (.brk 1)
        (registers np t w a d (zeroA A) (zeroA A) s2 pl) :=
      subExecA_nodeSeqBrk (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (by decide) h6 (subExecA_decZero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA ⟨6, by decide⟩ rfl)
    exact subExecA_nodeLeftBrk1 (root := registerDAG) h7
  · intro hne
    rcases (dagNd_6_runsA hPA np t w a d s2 pl h s1).2 hne with ⟨h', h6⟩ | ⟨s1', hs1', h6⟩
    · have h7 : SubExecA registerDAG (fun _ => .halt) A registerNode_7 (registers np t w a d h s1 s2 pl) .norm
          (registers np t w a d h' (zeroA A) s2 pl) :=
        subExecA_nodeLeftBrk1 (root := registerDAG) h6
      exact subExecA_nodeSeqBrk (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (by decide) h7 (dagNd_10_runsA hPA np t w a d s2 pl h'
        (zeroA A))
    · rcases pa_cases hPA s1' with hzs | ⟨v', rfl⟩
      · exact absurd hzs (fun hz => pa_lt_irrefl hPA _ (hz ▸ hs1'))
      · have hdec6 : SubExecA registerDAG (fun _ => .halt) A registerNode_1 (registers np t w a d (zeroA A) (succA A v') s2 pl) .norm
            (registers np t w a d (zeroA A) v' s2 pl) := by
          dsimp only [Berkeley_279.Search.registers]
          rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨np, t, w, a, d, (zeroA A), (succA A v'), s2, pl⟩ v')]
          exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
        have h7 : SubExecA registerDAG (fun _ => .halt) A registerNode_7 (registers np t w a d h s1 s2 pl) .norm
            (registers np t w a d (zeroA A) v' s2 pl) :=
          subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h6 hdec6
        exact subExecA_nodeSeqBrk (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (by decide) h7 (dagNd_10_runsA hPA np t w a d s2 pl
          (zeroA A) v')

-- Helper: move/copy loops `registerNode_19`, `registerNode_26`, `registerNode_29`
theorem dagNd_19_runsA (np t w a d h pl : A) (_k s1 s2 : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_19 (registers np t w a d h s1 s2 pl) .norm
      (registers np t w a d h (addA A s1 s2) (zeroA A) pl) := by
  convert subExecA_transfer hPA ⟨7, by decide⟩ ⟨6, by decide⟩ (by decide)
      (registers np t w a d h s1 s2 pl) using 1 <;>
    first | rfl | (funext reg; match reg with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
      | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl)

theorem dagNd_25_runsA (np t a d h s1 pl : A) (w s2 : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_25 (registers np t w a d h s1 s2 pl) .norm
      (registers np t (addA A w s2) a d h s1 (zeroA A) pl) := by
  convert subExecA_transfer hPA ⟨7, by decide⟩ ⟨2, by decide⟩ (by decide)
      (registers np t w a d h s1 s2 pl) using 1 <;>
    first | rfl | (funext reg; match reg with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
      | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl)

theorem dagNd_28_runsA (np t w a d pl : A) (h s1 s2 : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_28 (registers np t w a d h s1 s2 pl) .norm
      (registers np t w a d (addA A h s1) (zeroA A) s2 pl) := by
  convert subExecA_transfer hPA ⟨6, by decide⟩ ⟨5, by decide⟩ (by decide)
      (registers np t w a d h s1 s2 pl) using 1 <;>
    first | rfl | (funext reg; match reg with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
      | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl)

theorem dagNd_16_zeroA (np t w a d h s2 pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_16 (registers np t w a d h (zeroA A) s2 pl) .norm
      (registers np t w a d h (zeroA A) s2 pl) :=
  subExecA_nodeLeftBrk1 (root := registerDAG) (subExecA_decZero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA ⟨6, by decide⟩ rfl)

theorem dagNd_16_succA (np t w a d h c s2 pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_16 (registers np t w a d h (succA A c) s2 pl) (.cont 1)
      (registers np t w a d h c (succA A s2) pl) := by
  have hdec6 : SubExecA registerDAG (fun _ => .halt) A registerNode_1 (registers np t w a d h (succA A c) s2 pl) .norm
      (registers np t w a d h c s2 pl) := by
    dsimp only [Berkeley_279.Search.registers]
    rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨np, t, w, a, d, h, (succA A c), s2, pl⟩ c)]
    exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
  have hinc7 : SubExecA registerDAG (fun _ => .halt) A registerNode_15 (registers np t w a d h c s2 pl) (.cont 2)
      (registers np t w a d h c (succA A s2) pl) := by
    dsimp only [Berkeley_279.Search.registers]
    rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₂ ⟨np, t, w, a, d, h, c, s2, pl⟩ (succA A s2))]
    exact subExecA_incContinue (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA ⟨7, by decide⟩ 2 _
  exact subExecA_nodeSeqContEsc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA hdec6 hinc7

theorem dagNd_22_step_zeroA (np t w a d h s2 pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_22 (registers np t w a d h (zeroA A) s2 pl) (.cont 1)
      (registers np t w a d h (succA A s2) (zeroA A) pl) := by
  have h16 := dagNd_16_zeroA hPA np t w a d h s2 pl
  have h19 := dagNd_19_runsA hPA np t w a d h pl (zeroA A) (zeroA A) s2
  rw [pa_zero_add hPA] at h19
  have h20 : SubExecA registerDAG (fun _ => .halt) A registerNode_20 (registers np t w a d h (zeroA A) s2 pl) .norm
      (registers np t w a d h s2 (zeroA A) pl) :=
    subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h16 h19
  have hinc6 : SubExecA registerDAG (fun _ => .halt) A registerNode_21 (registers np t w a d h s2 (zeroA A) pl) (.cont 2)
      (registers np t w a d h (succA A s2) (zeroA A) pl) := by
    dsimp only [Berkeley_279.Search.registers]
    rw [← (OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .scratch₁ ⟨np, t, w, a, d, h, s2, (zeroA A), pl⟩ (succA A s2))]
    exact subExecA_incContinue (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA ⟨6, by decide⟩ 2 _
  exact subExecA_nodeSeqContEsc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h20 hinc6

theorem dagNd_22_step_succA (np t w a d h c s2 pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_22 (registers np t w a d h (succA A c) s2 pl) (.cont 1)
      (registers np t w a d h c (succA A s2) pl) :=
  subExecA_nodeLeftCont (root := registerDAG) (by decide)
    (subExecA_nodeLeftCont (root := registerDAG) (by decide) (dagNd_16_succA hPA np t w a d h c s2 pl))

theorem dagNd_23_diagA (np t a d_r h pl : A) (w : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_23 (registers np t w a d_r h (zeroA A) (zeroA A) pl) .norm
      (registers np t (zeroA A) a d_r h (fstC A w) (sndC A w) pl) := by
  refine OpenTuring.RegisterMachine.ModelTree.Loops.unpair
    (root := registerDAG) (fallback := fun _ => .halt) (size := 6)
    (l := registerNode_14) (r := registerNode_22) hPA registerDAG_wellFormed
    (fun n x y => registers np t n a d_r h x y pl) ?_ ?_ ?_ ?_ ?_ w
  · intro f g u hf hg hu reg
    match reg with
    | ⟨2, _⟩ => exact hf
    | ⟨6, _⟩ => exact hg
    | ⟨7, _⟩ => exact hu
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨8, _⟩ => exact .const _
  · intro x y
    exact subExecA_nodeLeftBrk1 (root := registerDAG) (subExecA_decZero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA ⟨2, by decide⟩ rfl)
  · intro n x y
    dsimp only [registers]
    rw [← Registers.assembleTotal_set registerPlacement registerPlacement_covers
      .stack ⟨np, t, succA A n, a, d_r, h, x, y, pl⟩ n]
    exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
  · intro n y
    exact dagNd_22_step_zeroA hPA np t n a d_r h y pl
  · intro n x y
    exact dagNd_22_step_succA hPA np t n a d_r h x y pl

theorem dagNd_26_runsA (np t w a d h pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_26 (registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (registers np t (sndC A w) a d h (fstC A w) (zeroA A) pl) := by
  have h24 := dagNd_23_diagA hPA np t a d h pl w
  have h26 := dagNd_25_runsA hPA np t a d h (fstC A w) pl (zeroA A) (sndC A w)
  rw [pa_zero_add hPA] at h26
  exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h24 h26

theorem dagNd_29_runsA (np t w a d pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_29 (registers np t w a d (zeroA A) (zeroA A) (zeroA A) pl) .norm
      (registers np t (sndC A w) a d (fstC A w) (zeroA A) (zeroA A) pl) := by
  have h27 := dagNd_26_runsA hPA np t w a d (zeroA A) pl
  have h29 := dagNd_28_runsA hPA np t (sndC A w) a d pl (zeroA A) (fstC A w) (zeroA A)
  rw [pa_zero_add hPA] at h29
  exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h27 h29

theorem dagNd_30_runsA (np t w a d h s1 pl : A) :
    (h = s1 → SubExecA registerDAG (fun _ => .halt) A registerNode_30 (registers np t w a d h s1 (zeroA A) pl) .halt
      (registers np t w a d (zeroA A) (zeroA A) (zeroA A) pl)) ∧
    (h ≠ s1 → SubExecA registerDAG (fun _ => .halt) A registerNode_30 (registers np t w a d h s1 (zeroA A) pl) .norm
      (registers np t (sndC A w) a d (fstC A w) (zeroA A) (zeroA A) pl)) := by
  constructor
  · intro heq
    exact subExecA_nodeLeftHalt (root := registerDAG) (subExecA_nodeSeqHalt (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA
      ((dagNd_11_runsA hPA np t w a d h s1 (zeroA A) pl).1 heq) (subExecA_halt (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA _))
  · intro hne
    exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA
      (subExecA_nodeLeftBrk1 (root := registerDAG) ((dagNd_11_runsA hPA np t w a d h s1 (zeroA A) pl).2 hne))
      (dagNd_29_runsA hPA np t w a d pl)


end RecordDAGA

end Berkeley_279.Search.ArithmeticTree
