/- Adapted from cited upstream arithmetic simulation proofs. See OpenTuring/NOTICE.md.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.RegisterMachine.ModelReachability
public import OpenTuring.RegisterMachine.Tree.Execution
public import OpenTuring.Arithmetic.RegisterDefinability

/-! Arithmetic execution of the program compiled from a structured register DAG. -/

@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace OpenTuring.RegisterMachine.ModelTree
open OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.RegisterMachine (ProgramTree DAGPrim)
open OpenTuring.RegisterMachine.ModelReachability
open OpenTuring.Arithmetic.Model

section SubExecA

variable {R : Nat}
variable {A : Type*} [L_arith.Structure A]

/-- Coded execution of any occurrence of a subtree in a compiled register DAG.
A control-flow exit reaches the resolved instruction with the specified registers.
A halt exit asserts model-coded halting from the entry state. -/
def SubExecA (root : ProgramTree R) (fallback : Program (Fin R) (Fin root.size)) (A : Type*) [L_arith.Structure A] (u : ProgramTree R)
    (regs₀ : Fin R → A) (ex : ProgramTree.Exit) (regs₁ : Fin R → A) : Prop :=
  ∀ (pref : List Bool) (k₀ : Fin root.size),
    ProgramTree.subtree root pref = some u →
    root.locate pref 0 = some k₀.val →
    match ex with
    | .halt => ArithRMHalts A (root.programWithFallback id fallback) ⟨k₀, regs₀⟩
    | _ => ∀ tgt : Fin root.size,
        ProgramTree.exitTarget root pref ex = some tgt →
        ∃ len a b : A,
          ArithRMReaches A (root.programWithFallback id fallback) len a b ⟨k₀, regs₀⟩ ⟨tgt, regs₁⟩

variable {root : ProgramTree R} {fallback : Program (Fin R) (Fin root.size)} (hPA : A ⊨ PA)
    {wellFormed : root.wellFormed = true} {depths : root.requiredDepths = (0, 0)}
    {resolved : ∀ pc : Fin root.size, root.instruction? id pc.val = some (root.programWithFallback id fallback pc)}
include hPA

include wellFormed in
theorem subExecA_inc (r : Fin R) (regs : Fin R → A) :
    SubExecA root fallback A (.leaf (.inc r)) regs .norm (Store.set regs r (succA A (regs r))) := by
  intro pref k₀ hsub hloc tgt htgt
  have instruction := ProgramTree.program_inc_of_leaf
    (mapReg := id) (fallback := fallback) wellFormed hloc hsub htgt
  have hstep : ArithRMStep A (root.programWithFallback id fallback) ⟨k₀, regs⟩ ⟨tgt, Store.set regs r (succA A (regs r))⟩ := by
    dsimp only [ArithRMStep]
    rw [instruction]
    rfl
  obtain ⟨a, b, reach⟩ := arithRMStep_single_step hPA (root.programWithFallback id fallback) hstep
  exact ⟨ofNatA A 1, a, b, reach⟩

include wellFormed depths in
theorem subExecA_decZero (r : Fin R) {regs : Fin R → A}
    (hz : regs r = zeroA A) :
    SubExecA root fallback A (.leaf (.dec r)) regs (.brk 1) regs := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    ProgramTree.program_dec_of_leaf (mapReg := id) (fallback := fallback) wellFormed hloc depths hsub
  have destination := Option.some.inj (atZero.symm.trans htgt)
  subst tgt
  have hstep : ArithRMStep A (root.programWithFallback id fallback) ⟨k₀, regs⟩ ⟨zeroTarget, regs⟩ := by
    dsimp only [ArithRMStep]
    rw [instruction]
    exact Or.inl ⟨hz, rfl⟩
  obtain ⟨a, b, reach⟩ := arithRMStep_single_step hPA (root.programWithFallback id fallback) hstep
  exact ⟨ofNatA A 1, a, b, reach⟩

include wellFormed depths in
theorem subExecA_decSucc {r : Fin R} {regs : Fin R → A} {v : A}
    (hsucc : regs r = succA A v) :
    SubExecA root fallback A (.leaf (.dec r)) regs .norm (Store.set regs r v) := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    ProgramTree.program_dec_of_leaf (mapReg := id) (fallback := fallback) wellFormed hloc depths hsub
  have destination := Option.some.inj (atPositive.symm.trans htgt)
  subst tgt
  have hstep : ArithRMStep A (root.programWithFallback id fallback) ⟨k₀, regs⟩ ⟨positive, Store.set regs r v⟩ := by
    dsimp only [ArithRMStep]
    rw [instruction]
    exact Or.inr ⟨v, hsucc, rfl⟩
  obtain ⟨a, b, reach⟩ := arithRMStep_single_step hPA (root.programWithFallback id fallback) hstep
  exact ⟨ofNatA A 1, a, b, reach⟩

include wellFormed in
theorem subExecA_clrDec (r : Fin R) (regs : Fin R → A) :
    SubExecA root fallback A (.leaf (.clrDec r)) regs .norm (Store.set regs r (zeroA A)) := by
  intro pref k₀ hsub hloc tgtFin htgt
  have instruction := ProgramTree.program_clrDec_of_leaf
    (mapReg := id) (fallback := fallback) wellFormed hloc hsub htgt
  have hprog : (root.programWithFallback id fallback) k₀ = .decNZ r tgtFin k₀ := by
    simpa only [id_eq] using instruction
  let packUpdZero : A → A := fun rc =>
    packFinA A (Store.set (unpackFinA A R rc) r (zeroA A))
  have hpackUpdZero_def : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (packUpdZero) (arguments 0)) :=
    OpenTuring.Arithmetic.RegisterDefinability.pack hPA
      (OpenTuring.Arithmetic.RegisterDefinability.update r
        (pa_definableFun1_unpackFinA hPA) (FiniteDefinableFunction.const _))
  have hP : FiniteDefinable L_arith A (fun xs : Fin 1 → A => ∀ rc : A,
      iterSndA A R rc = zeroA A →
      unpackFinA A R rc r = xs 0 →
      ArithRMReachesExistsCode A (root.programWithFallback id fallback)
        (cPairA A (ofNatA A k₀.val) rc)
        (cPairA A (ofNatA A tgtFin.val) (packUpdZero rc))) := by
    apply FiniteDefinable.all (R := fun (xs : Fin 1 → A) rc =>
      iterSndA A R rc = zeroA A → unpackFinA A R rc r = xs 0 →
      ArithRMReachesExistsCode A (root.programWithFallback id fallback)
        (cPairA A (ofNatA A k₀.val) rc)
        (cPairA A (ofNatA A tgtFin.val) (packUpdZero rc)))
    have hiter := ((pa_definableFun1_iterSndA hPA R).reindex (![1] : Fin 1 → Fin 2)).eq
      (.const (zeroA A))
    have hunp := ((pa_definableFun1_unpackFinA hPA r).reindex (![1] : Fin 1 → Fin 2)).eq
      (.proj 0)
    have hstart := (pa_definableFun2_cPair hPA).app₂ (n := 2)
      (.const (ofNatA A k₀.val)) (.proj 1)
    have hfinish := (pa_definableFun2_cPair hPA).app₂ (.const (ofNatA A tgtFin.val))
      (hpackUpdZero_def.reindex (![1] : Fin 1 → Fin 2))
    exact hiter.imp (hunp.imp
      ((pa_definable2_arithRMReachesExists hPA (root.programWithFallback id fallback)).app₂
        hstart hfinish))
  have hloop : ∀ (v rc : A), iterSndA A R rc = zeroA A →
      unpackFinA A R rc r = v →
      ArithRMReachesExistsCode A (root.programWithFallback id fallback)
        (cPairA A (ofNatA A k₀.val) rc)
        (cPairA A (ofNatA A tgtFin.val) (packUpdZero rc)) := by
    refine pa_induction hPA hP ?_ ?_
    · intro rc hrc hrv
      have hpack : rc = packFinA A (unpackFinA A R rc) :=
        (pa_packFinA_unpackFinA_iff hPA rc).mpr hrc
      let rs := unpackFinA A R rc
      have hs0_eq : cPairA A (ofNatA A k₀.val) rc = encodeRMStateA A ⟨k₀, rs⟩ := by
        unfold encodeRMStateA; rw [← hpack]
      have hrs_upd : Store.set rs r (zeroA A) = rs := by
        funext i
        dsimp only [Store.set]
        split
        · subst_vars; exact hrv.symm
        · rfl
      have hs1_eq : cPairA A (ofNatA A tgtFin.val) (packUpdZero rc) =
          encodeRMStateA A ⟨tgtFin, rs⟩ := by
        simp only [packUpdZero, encodeRMStateA, rs, hrs_upd]
      have hstep : ArithRMStep A (root.programWithFallback id fallback) ⟨k₀, rs⟩ ⟨tgtFin, rs⟩ := by
        dsimp only [ArithRMStep]; rw [hprog]; exact Or.inl ⟨hrv, rfl⟩
      rcases arithRMStep_single_step hPA (root.programWithFallback id fallback) hstep with ⟨a, b, hreach⟩
      exact ⟨⟨k₀, rs⟩, ⟨tgtFin, rs⟩, ofNatA A 1, a, b, hs0_eq, hs1_eq, hreach⟩
    · intro v' ih rc hrc hrv
      have hpack : rc = packFinA A (unpackFinA A R rc) :=
        (pa_packFinA_unpackFinA_iff hPA rc).mpr hrc
      let rs := unpackFinA A R rc
      let rs' := Store.set rs r v'
      let rc' := packFinA A rs'
      have hs0_eq : cPairA A (ofNatA A k₀.val) rc = encodeRMStateA A ⟨k₀, rs⟩ := by
        unfold encodeRMStateA; rw [← hpack]
      have hstep : ArithRMStep A (root.programWithFallback id fallback) ⟨k₀, rs⟩ ⟨k₀, rs'⟩ := by
        dsimp only [ArithRMStep]; rw [hprog]; exact Or.inr ⟨v', hrv, rfl⟩
      rcases arithRMStep_single_step hPA (root.programWithFallback id fallback) hstep with ⟨a1, b1, hreach1⟩
      have hrc' : iterSndA A R rc' = zeroA A := pa_iterSndA_packFinA hPA rs'
      have hrv' : unpackFinA A R rc' r = v' := by
        simp [rc', pa_unpackFin_packFin hPA, rs', Store.set]
      rcases ih rc' hrc' hrv' with ⟨s₁', s₂', len2, a2, b2, hs1', hs2', hreach2⟩
      have hs1'_eq : s₁' = ⟨k₀, rs'⟩ :=
        pa_encodeRMState_inj hPA (hs1'.symm.trans rfl)
      subst hs1'_eq
      have hupd_eq : Store.set (unpackFinA A R rc') r (zeroA A) =
          Store.set rs r (zeroA A) := by
        funext i
        simp only [rc', pa_unpackFin_packFin hPA, rs', Store.set]
        split <;> rfl
      have hs2'_eq : s₂' = ⟨tgtFin, Store.set rs r (zeroA A)⟩ := by
        apply pa_encodeRMState_inj hPA
        rw [← hs2', ← hupd_eq]
        rfl
      subst hs2'_eq
      rcases OpenTuring.Arithmetic.BetaTraces.trans hPA hreach1 hreach2 with ⟨a, b, hreach⟩
      exact ⟨⟨k₀, rs⟩, ⟨tgtFin, Store.set rs r (zeroA A)⟩,
        addA A (ofNatA A 1) len2, a, b, hs0_eq, rfl, hreach⟩
  have hmain := hloop (regs r) (packFinA A regs)
    (pa_iterSndA_packFinA hPA regs) (by rw [pa_unpackFin_packFin hPA])
  rcases hmain with ⟨s₁, s₂, len, a, b, h1, h2, hreach⟩
  have hs1_eq : s₁ = ⟨k₀, regs⟩ := pa_encodeRMState_inj hPA (h1.symm.trans rfl)
  have hs2_eq : s₂ = ⟨tgtFin, Store.set regs r (zeroA A)⟩ := by
    apply pa_encodeRMState_inj hPA
    rw [← h2]
    simp [packUpdZero, pa_unpackFin_packFin hPA, encodeRMStateA]
  subst hs1_eq; subst hs2_eq
  exact ⟨len, a, b, hreach⟩

include wellFormed in
theorem subExecA_breakTo (d : ℕ) (regs : Fin R → A) :
    SubExecA root fallback A (.leaf (.breakTo d)) regs (.brk d) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have instruction := ProgramTree.program_breakTo_of_leaf
    (mapReg := id) (fallback := fallback) wellFormed hloc hsub htgt
  have hstep : ArithRMStep A (root.programWithFallback id fallback) ⟨k₀, regs⟩ ⟨tgt, regs⟩ := by
    dsimp only [ArithRMStep]
    rw [instruction]
  obtain ⟨a, b, reach⟩ := arithRMStep_single_step hPA (root.programWithFallback id fallback) hstep
  exact ⟨ofNatA A 1, a, b, reach⟩

include wellFormed in
theorem subExecA_continueTo (d : ℕ) (regs : Fin R → A) :
    SubExecA root fallback A (.leaf (.continueTo d)) regs (.cont d) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have instruction := ProgramTree.program_continueTo_of_leaf
    (mapReg := id) (fallback := fallback) wellFormed hloc hsub htgt
  have hstep : ArithRMStep A (root.programWithFallback id fallback) ⟨k₀, regs⟩ ⟨tgt, regs⟩ := by
    dsimp only [ArithRMStep]
    rw [instruction]
  obtain ⟨a, b, reach⟩ := arithRMStep_single_step hPA (root.programWithFallback id fallback) hstep
  exact ⟨ofNatA A 1, a, b, reach⟩

include wellFormed in
theorem subExecA_incContinue (r : Fin R) (d : ℕ) (regs : Fin R → A) :
    SubExecA root fallback A (.leaf (.incContinue r d)) regs (.cont d)
      (Store.set regs r (succA A (regs r))) := by
  intro pref k₀ hsub hloc tgt htgt
  have instruction := ProgramTree.program_incContinue_of_leaf
    (mapReg := id) (fallback := fallback) wellFormed hloc hsub htgt
  have hstep : ArithRMStep A (root.programWithFallback id fallback) ⟨k₀, regs⟩ ⟨tgt, Store.set regs r (succA A (regs r))⟩ := by
    dsimp only [ArithRMStep]
    rw [instruction]
    rfl
  obtain ⟨a, b, reach⟩ := arithRMStep_single_step hPA (root.programWithFallback id fallback) hstep
  exact ⟨ofNatA A 1, a, b, reach⟩

include wellFormed in
theorem subExecA_incBreak (r : Fin R) (d : ℕ) (regs : Fin R → A) :
    SubExecA root fallback A (.leaf (.incBreak r d)) regs (.brk d)
      (Store.set regs r (succA A (regs r))) := by
  intro pref k₀ hsub hloc tgt htgt
  have instruction := ProgramTree.program_incBreak_of_leaf
    (mapReg := id) (fallback := fallback) wellFormed hloc hsub htgt
  have hstep : ArithRMStep A (root.programWithFallback id fallback) ⟨k₀, regs⟩ ⟨tgt, Store.set regs r (succA A (regs r))⟩ := by
    dsimp only [ArithRMStep]
    rw [instruction]
    rfl
  obtain ⟨a, b, reach⟩ := arithRMStep_single_step hPA (root.programWithFallback id fallback) hstep
  exact ⟨ofNatA A 1, a, b, reach⟩

include wellFormed in
theorem subExecA_halt (regs : Fin R → A) :
    SubExecA root fallback A (.leaf .halt) regs .halt regs := by
  intro pref k₀ hsub hloc
  have instruction := ProgramTree.program_halt_of_leaf
    (mapReg := id) (fallback := fallback) wellFormed hloc hsub
  have hprog : (root.programWithFallback id fallback) k₀ = .halt := by
    exact instruction
  rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A)
      (encodeRMStateA A ⟨k₀, regs⟩) with ⟨a, b, _, h0⟩
  exact ⟨zeroA A, a, b, ⟨k₀, regs⟩,
    ⟨h0, fun i hi => absurd hi (pa_not_lt_zero hPA i), h0⟩, hprog⟩

/- The same tree composition laws serve standard and nonstandard arithmetic.
Only transitivity of the supplied run relation and prepending a halting run
are model-specific. -/
omit hPA in
private abbrev subtreeReach (a : Fin root.size) (x : Fin R → A)
    (b : Fin root.size) (y : Fin R → A) : Prop :=
  ∃ len c d : A, ArithRMReaches A (root.programWithFallback id fallback) len c d ⟨a, x⟩ ⟨b, y⟩

omit hPA in
private abbrev subtreeHalt (pc : Fin root.size) (regs : Fin R → A) : Prop :=
  ArithRMHalts A (root.programWithFallback id fallback) ⟨pc, regs⟩

private theorem subtreeReach_trans {a b c : Fin root.size}
    {x y z : Fin R → A} (h1 : subtreeReach (root := root) (fallback := fallback) a x b y)
    (h2 : subtreeReach (root := root) (fallback := fallback) b y c z) : subtreeReach (root := root) (fallback := fallback) a x c z := by
  obtain ⟨n, a1, b1, h1⟩ := h1
  obtain ⟨m, a2, b2, h2⟩ := h2
  obtain ⟨a3, b3, h3⟩ := OpenTuring.Arithmetic.BetaTraces.trans hPA h1 h2
  exact ⟨addA A n m, a3, b3, h3⟩

private theorem subtreeHalt_prepend {a b : Fin root.size}
    {x y : Fin R → A} (h1 : subtreeReach (root := root) (fallback := fallback) a x b y)
    (h2 : subtreeHalt (root := root) (fallback := fallback) b y) : subtreeHalt (root := root) (fallback := fallback) a x := by
  obtain ⟨n, a1, b1, h1⟩ := h1
  obtain ⟨m, a2, b2, finish, h2, stop⟩ := h2
  obtain ⟨a3, b3, h3⟩ := OpenTuring.Arithmetic.BetaTraces.trans hPA h1 h2
  exact ⟨addA A n m, a3, b3, finish, h3, stop⟩

omit hPA in
theorem subExecA_nodeLeftHalt {n : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ : Fin R → A}
    (hl : SubExecA root fallback A l regs₀ .halt regs₁) :
    SubExecA root fallback A (.node n l r) regs₀ .halt regs₁ :=
  ProgramTree.SubtreeExecution.nodeLeftHalt (regs₁ := regs₁)
    (root := root) (reaches := subtreeReach (root := root) (fallback := fallback)) (halts := subtreeHalt (root := root) (fallback := fallback))
    hl

omit hPA in
theorem subExecA_nodeLeftBrk1 {n : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ : Fin R → A}
    (hl : SubExecA root fallback A l regs₀ (.brk 1) regs₁) :
    SubExecA root fallback A (.node n l r) regs₀ .norm regs₁ :=
  ProgramTree.SubtreeExecution.nodeLeftBrk1
    (root := root) (reaches := subtreeReach (root := root) (fallback := fallback)) (halts := subtreeHalt (root := root) (fallback := fallback))
    hl

omit hPA in
theorem subExecA_nodeLeftBrkSucc {n d : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ : Fin R → A}
    (hl : SubExecA root fallback A l regs₀ (.brk (d + 2)) regs₁) :
    SubExecA root fallback A (.node n l r) regs₀ (.brk (d + 1)) regs₁ :=
  ProgramTree.SubtreeExecution.nodeLeftBrkSucc
    (root := root) (reaches := subtreeReach (root := root) (fallback := fallback)) (halts := subtreeHalt (root := root) (fallback := fallback))
    hl

omit hPA in
theorem subExecA_nodeLeftCont {n d : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ : Fin R → A} (hd : 0 < d)
    (hl : SubExecA root fallback A l regs₀ (.cont d) regs₁) :
    SubExecA root fallback A (.node n l r) regs₀ (.cont d) regs₁ :=
  ProgramTree.SubtreeExecution.nodeLeftCont
    (root := root) (reaches := subtreeReach (root := root) (fallback := fallback)) (halts := subtreeHalt (root := root) (fallback := fallback))
    hd hl

include wellFormed in
theorem subExecA_nodeSeqHalt {n : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Fin R → A}
    (hl : SubExecA root fallback A l regs₀ .norm regs₁)
    (hr : SubExecA root fallback A r regs₁ .halt regs₂) :
    SubExecA root fallback A (.node n l r) regs₀ .halt regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqHalt (regs₂ := regs₂)
    (root := root) (reaches := subtreeReach (root := root) (fallback := fallback)) (halts := subtreeHalt (root := root) (fallback := fallback))
    wellFormed (subtreeHalt_prepend (root := root) hPA) hl hr

include wellFormed in
theorem subExecA_nodeSeqNorm {n : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Fin R → A}
    (hl : SubExecA root fallback A l regs₀ .norm regs₁)
    (hr : SubExecA root fallback A r regs₁ .norm regs₂) :
    SubExecA root fallback A (.node n l r) regs₀ .norm regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqNorm
    (root := root) (reaches := subtreeReach (root := root) (fallback := fallback)) (halts := subtreeHalt (root := root) (fallback := fallback))
    wellFormed (subtreeReach_trans (root := root) hPA) hl hr

include wellFormed in
theorem subExecA_nodeSeqBrk {n d : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Fin R → A} (hd : 0 < d)
    (hl : SubExecA root fallback A l regs₀ .norm regs₁)
    (hr : SubExecA root fallback A r regs₁ (.brk d) regs₂) :
    SubExecA root fallback A (.node n l r) regs₀ (.brk d) regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqBrk
    (root := root) (reaches := subtreeReach (root := root) (fallback := fallback)) (halts := subtreeHalt (root := root) (fallback := fallback))
    wellFormed (subtreeReach_trans (root := root) hPA) hd hl hr

include wellFormed in
theorem subExecA_nodeSeqContEsc {n d : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Fin R → A}
    (hl : SubExecA root fallback A l regs₀ .norm regs₁)
    (hr : SubExecA root fallback A r regs₁ (.cont (d + 2)) regs₂) :
    SubExecA root fallback A (.node n l r) regs₀ (.cont (d + 1)) regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqContEsc
    (root := root) (reaches := subtreeReach (root := root) (fallback := fallback)) (halts := subtreeHalt (root := root) (fallback := fallback))
    wellFormed (subtreeReach_trans (root := root) hPA) hl hr

include wellFormed in
theorem subExecA_nodeSeqContLoop {n : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ regs₃ : Fin R → A} {ex : ProgramTree.Exit}
    (hl : SubExecA root fallback A l regs₀ .norm regs₁)
    (hr : SubExecA root fallback A r regs₁ (.cont 1) regs₂)
    (ih : SubExecA root fallback A (.node n l r) regs₂ ex regs₃) :
    SubExecA root fallback A (.node n l r) regs₀ ex regs₃ :=
  ProgramTree.SubtreeExecution.nodeSeqContLoop
    (root := root) (reaches := subtreeReach (root := root) (fallback := fallback)) (halts := subtreeHalt (root := root) (fallback := fallback))
    wellFormed (subtreeReach_trans (root := root) hPA) (subtreeHalt_prepend (root := root) hPA) hl hr ih

include wellFormed resolved in
theorem subExecA_decCont1_zero (r : Fin R) {regs : Fin R → A}
    (hz : regs r = zeroA A) :
    SubExecA root fallback A (.leaf (.decCont1 r)) regs (.contBrk 2) regs := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    ProgramTree.program_decCont1_of_leaf (mapReg := id) (fallback := fallback) wellFormed hloc hsub (resolved k₀)
  have destination := Option.some.inj (atZero.symm.trans htgt)
  subst tgt
  have hstep : ArithRMStep A (root.programWithFallback id fallback) ⟨k₀, regs⟩ ⟨zeroTarget, regs⟩ := by
    dsimp only [ArithRMStep]
    rw [instruction]
    exact Or.inl ⟨hz, rfl⟩
  obtain ⟨a, b, reach⟩ := arithRMStep_single_step hPA (root.programWithFallback id fallback) hstep
  exact ⟨ofNatA A 1, a, b, reach⟩

include wellFormed resolved in
theorem subExecA_decCont1_succ {r : Fin R} {regs : Fin R → A} {v : A}
    (hsucc : regs r = succA A v) :
    SubExecA root fallback A (.leaf (.decCont1 r)) regs (.cont 1) (Store.set regs r v) := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    ProgramTree.program_decCont1_of_leaf (mapReg := id) (fallback := fallback) wellFormed hloc hsub (resolved k₀)
  have destination := Option.some.inj (atPositive.symm.trans htgt)
  subst tgt
  have hstep : ArithRMStep A (root.programWithFallback id fallback) ⟨k₀, regs⟩ ⟨positive, Store.set regs r v⟩ := by
    dsimp only [ArithRMStep]
    rw [instruction]
    exact Or.inr ⟨v, hsucc, rfl⟩
  obtain ⟨a, b, reach⟩ := arithRMStep_single_step hPA (root.programWithFallback id fallback) hstep
  exact ⟨ofNatA A 1, a, b, reach⟩

include wellFormed in
theorem subExecA_nodeSeqContBrk1 {n : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Fin R → A}
    (hl : SubExecA root fallback A l regs₀ .norm regs₁)
    (hr : SubExecA root fallback A r regs₁ (.contBrk 1) regs₂) :
    SubExecA root fallback A (.node n l r) regs₀ .norm regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqContBrk1
    (root := root) (reaches := subtreeReach (root := root) (fallback := fallback)) (halts := subtreeHalt (root := root) (fallback := fallback))
    wellFormed (subtreeReach_trans (root := root) hPA) hl hr

include wellFormed in
theorem subExecA_nodeSeqContBrkEsc {n d : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Fin R → A}
    (hl : SubExecA root fallback A l regs₀ .norm regs₁)
    (hr : SubExecA root fallback A r regs₁ (.contBrk (d + 2)) regs₂) :
    SubExecA root fallback A (.node n l r) regs₀ (.contBrk (d + 1)) regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqContBrkEsc
    (root := root) (reaches := subtreeReach (root := root) (fallback := fallback)) (halts := subtreeHalt (root := root) (fallback := fallback))
    wellFormed (subtreeReach_trans (root := root) hPA) hl hr


end SubExecA

end OpenTuring.RegisterMachine.ModelTree
