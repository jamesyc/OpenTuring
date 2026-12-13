/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.Arithmetic.Model.BinaryHistory.Reach
public import OpenTuring.RegisterMachine.ModelDefinability
public import OpenTuring.RegisterMachine.Tape.UnaryDecoder

/-! Symbolic tape simulation of contextual DAG register programs in arbitrary models of Peano arithmetic. -/

@[expose] public section

namespace OpenTuring.RegisterMachine.UnaryDecoder

open OpenTuring.Encoding.Bits (bits bits_nil bits_cons bits_mod_two bits_div_two bits_append bits_replicate_true bits_lt_pow2)
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Machine.Binary.Terminal OpenTuring.RegisterMachine
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.RegisterMachine.ModelDefinability OpenTuring.RegisterMachine.ModelReachability
open OpenTuring.RegisterMachine.UnaryDecoder.LeftShiftArithHW
open OpenTuring.Machine.Binary.Terminal.Window OpenTuring.RegisterMachine.UnaryFrame
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.RegisterMachine.ModelDefinability OpenTuring.RegisterMachine.ModelReachability
open OpenTuring.Arithmetic.Model.BinaryHistory.ArithBoot

section ArithTreeDAG

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in
/-- Encode a concrete list of booleans `xs` concatenated with an arbitrary tail `tail : A`. -/
noncomputable def listCodeA (A : Type) [L_arith.Structure A] (xs : List Bool) (tail : A) : A :=
  addA A (ofNatA A (bits xs)) (mulA A (pow2A A (ofNatA A xs.length)) tail)

theorem listCodeA_nil (tail : A) : listCodeA A [] tail = tail := by
  simp [listCodeA, ofNat_zero_eq, pa_pow2_zero hPA, pa_one_mul hPA, pa_zero_add hPA]

theorem listCodeA_cons (b : Bool) (bs : List Bool) (tail : A) :
    listCodeA A (b :: bs) tail =
      addA A (ofNatA A (if b then 1 else 0)) (mulA A (ofNatA A 2) (listCodeA A bs tail)) := by
  unfold listCodeA
  simp only [bits_cons, List.length_cons]
  have hp : pow2A A (ofNatA A (bs.length + 1)) =
    mulA A (ofNatA A 2) (pow2A A (ofNatA A bs.length)) := by
    change pow2A A (succA A (ofNatA A bs.length)) = _
    exact pa_pow2_succ hPA (ofNatA A bs.length)
  rw [← pa_ofNat_add hPA, ← pa_ofNat_mul hPA, hp, pa_mul_add hPA, pa_mul_assoc hPA,
    pa_add_assoc hPA]

theorem listCodeA_append (xs ys : List Bool) (tail : A) :
    listCodeA A (xs ++ ys) tail = listCodeA A xs (listCodeA A ys tail) := by
  induction xs generalizing ys tail with
  | nil => simp [listCodeA_nil hPA]
  | cons b bs ih => simp [listCodeA_cons hPA, ih]

theorem listCodeA_ofNat (xs : List Bool) (n : ℕ) :
    listCodeA A xs (ofNatA A n) = ofNatA A (bits xs + 2 ^ xs.length * n) := by
  unfold listCodeA
  rw [pa_pow2_ofNat hPA, pa_ofNat_mul hPA, pa_ofNat_add hPA]

omit hPA in
/-- Configuration code at `(q, L, c, R)` where `wl`, `c :: rs` sit inside the window with
arbitrary exterior tails `Lext`, `Rext : A`. -/
noncomputable def winCfgA {N : ℕ} (A : Type) [L_arith.Structure A] (q : Fin N)
    (wl : List Bool) (c : Bool) (rs : List Bool) (Lext Rext : A) : A :=
  cPairA A (ofNatA A (q.val + 1))
    (cPairA A (listCodeA A wl Lext)
      (cPairA A (ofNatA A (if c then 1 else 0)) (listCodeA A rs Rext)))

omit hPA in
/-- Configuration code parameterized by full left and right tape numbers `(L, rTotal)` in `A`. -/
noncomputable def cfgRC {N : ℕ} (A : Type) [L_arith.Structure A] (q : Fin N) (L rTotal : A) : A :=
  cPairA A (ofNatA A (q.val + 1))
    (cPairA A L
      (cPairA A (modA A rTotal (ofNatA A 2)) (divA A rTotal (ofNatA A 2))))

theorem winCfgA_eq_cfgRC {N : ℕ} (q : Fin N) (wl : List Bool) (c : Bool) (rs : List Bool)
    (Lext Rext : A) :
    winCfgA A q wl c rs Lext Rext =
      cfgRC A q (listCodeA A wl Lext) (listCodeA A (c :: rs) Rext) := by
  unfold winCfgA cfgRC
  rw [listCodeA_cons hPA, pa_mod_two_mul_add hPA, pa_div_two_mul_add hPA]

theorem twStep_arithSound_go {N : ℕ} (M : TM N) (Lext Rext : A)
    {q : Fin N} {wl : List Bool} {c : Bool} {rs : List Bool}
    {q' : Fin N} {wl' : List Bool} {c' : Bool} {rs' : List Bool}
    (hstep : twStep M q wl (c :: rs) = some (some q', wl', c' :: rs')) :
    ArithStepA A M (winCfgA A q wl c rs Lext Rext) (winCfgA A q' wl' c' rs' Lext Rext) := by
  rw [twStep_cons] at hstep
  unfold ArithStepA winCfgA
  simp only [cFstA, cSndA, pa_cUnpair_cPair hPA]
  right
  refine ⟨q, c, rfl, rfl, ?_⟩
  cases htr : M.trans q c with
  | mk w d nxt =>
    rw [htr] at hstep
    cases d with
    | right =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨hnxt, hwl', hwr'⟩
      subst hnxt; subst hwl'; subst hwr'
      simp only [stateToNat, listCodeA_cons hPA, pa_div_two_mul_add hPA, pa_mod_two_mul_add hPA]
    | left =>
      cases wl with
      | nil => simp at hstep
      | cons a ls =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨hnxt, hwl', hwr'⟩
        subst hnxt; subst hwl'; cases hwr'
        dsimp only
        simp only [stateToNat, listCodeA_cons hPA, pa_div_two_mul_add hPA, pa_mod_two_mul_add hPA]

theorem twStep_arithSound_halt {N : ℕ} (M : TM N) (Lext Rext : A)
    {q : Fin N} {wl : List Bool} {c : Bool} {rs wr' : List Bool} {wl' : List Bool}
    (hstep : twStep M q wl (c :: rs) = some (none, wl', wr')) :
    ∃ z', ArithStepA A M (winCfgA A q wl c rs Lext Rext) z' ∧ cFstA A z' = zeroA A := by
  rw [twStep_cons] at hstep
  cases htr : M.trans q c with
  | mk w d nxt =>
    rw [htr] at hstep
    have hnxt : nxt = none := by
      cases d with
      | right => simp only [Option.some.injEq, Prod.mk.injEq] at hstep; exact hstep.1
      | left =>
        cases wl with
        | nil => simp at hstep
        | cons _ _ => simp only [Option.some.injEq, Prod.mk.injEq] at hstep; exact hstep.1
    subst hnxt
    cases d with
    | right =>
      refine ⟨cPairA A (zeroA A) (cPairA A (addA A (ofNatA A (if w then 1 else 0))
          (mulA A (ofNatA A 2) (listCodeA A wl Lext)))
        (cPairA A (modA A (listCodeA A rs Rext) (ofNatA A 2))
          (divA A (listCodeA A rs Rext) (ofNatA A 2)))), ?_, ?_⟩
      · unfold ArithStepA winCfgA
        simp only [cFstA, cSndA, pa_cUnpair_cPair hPA]
        right
        exact ⟨q, c, rfl, rfl, by simp [htr, stateToNat, ofNat_zero_eq]⟩
      · simp [cFstA, pa_cUnpair_cPair hPA]
    | left =>
      refine ⟨cPairA A (zeroA A) (cPairA A (divA A (listCodeA A wl Lext) (ofNatA A 2))
        (cPairA A (modA A (listCodeA A wl Lext) (ofNatA A 2))
          (addA A (ofNatA A (if w then 1 else 0)) (mulA A (ofNatA A 2) (listCodeA A rs Rext))))),
            ?_, ?_⟩
      · unfold ArithStepA winCfgA
        simp only [cFstA, cSndA, pa_cUnpair_cPair hPA]
        right
        exact ⟨q, c, rfl, rfl, by simp [htr, stateToNat, ofNat_zero_eq]⟩
      · simp [cFstA, pa_cUnpair_cPair hPA]

private theorem interiorArithStep {N : Nat} (M : TM N) (Lext Rext : A) :
    OpenTuring.Machine.ListWindow.InteriorEdge (transition M)
      (fun q wl bit rest => winCfgA A q wl bit rest Lext Rext) (ArithStepA A M) := by
  intro q q' left left' bit bit' rest rest' moved
  exact twStep_arithSound_go hPA M Lext Rext moved

private theorem arithReach_of_windowPath {N : Nat} (M : TM N) {k : Nat} {start finish : A}
    (path : OpenTuring.Machine.ListWindow.Path (ArithStepA A M) k start finish) :
    ArithReach A M start finish :=
  path.reach (arithReach_refl hPA M) fun moved rest => arithReach_trans hPA
    (arithReach_single hPA moved) rest

theorem twRun_arithSound {N : ℕ} (M : TM N) (Lext Rext : A)
    (stop : Fin N → List Bool → Bool) (f : ℕ)
    {q q' : Fin N} {wl wl' : List Bool} {c c' : Bool} {rs rs' : List Bool}
    (hrun : twRun M stop f q wl (c :: rs) = some (q', wl', c' :: rs')) :
    ArithReach A M (winCfgA A q wl c rs Lext Rext) (winCfgA A q' wl' c' rs' Lext Rext) := by
  obtain ⟨_, _, _, path⟩ := OpenTuring.Machine.ListWindow.run_path
    (config := fun q wl bit rest => winCfgA A q wl bit rest Lext Rext)
    (edge := ArithStepA A M) (interiorArithStep hPA M Lext Rext) hrun
  exact arithReach_of_windowPath hPA M path

/-- A forced window step gives a genuine first transition in the arithmetic model. -/
theorem twRun1_arithFirstStep {N : ℕ} (M : TM N) (Lext Rext : A)
    (stop : Fin N → List Bool → Bool) (f : ℕ)
    {q q' : Fin N} {wl wl' : List Bool} {c c' : Bool} {rs rs' : List Bool}
    (hrun : twRun1 M stop f q wl (c :: rs) = some (q', wl', c' :: rs')) :
    ∃ middle, ArithStepA A M (winCfgA A q wl c rs Lext Rext) middle ∧
      ArithReach A M middle (winCfgA A q' wl' c' rs' Lext Rext) := by
  obtain ⟨_, positive, _, _, path⟩ := OpenTuring.Machine.ListWindow.run1_path
    (config := fun q wl bit rest => winCfgA A q wl bit rest Lext Rext)
    (edge := ArithStepA A M) (interiorArithStep hPA M Lext Rext) hrun
  obtain ⟨middle, _, moved, rest⟩ := path.firstStep positive
  exact ⟨middle, moved, arithReach_of_windowPath hPA M rest⟩

theorem twRun1_arithSound {N : ℕ} (M : TM N) (Lext Rext : A)
    (stop : Fin N → List Bool → Bool) (f : ℕ)
    {q q' : Fin N} {wl wl' : List Bool} {c c' : Bool} {rs rs' : List Bool}
    (hrun : twRun1 M stop f q wl (c :: rs) = some (q', wl', c' :: rs')) :
    ArithReach A M (winCfgA A q wl c rs Lext Rext) (winCfgA A q' wl' c' rs' Lext Rext) := by
  obtain ⟨_, moved, rest⟩ := twRun1_arithFirstStep hPA M Lext Rext stop f hrun
  exact arithReach_trans hPA (arithReach_single hPA moved) rest

theorem twRunHalt_arithSound {N : ℕ} (M : TM N) (Lext Rext : A)
    (f : ℕ) {q : Fin N} {wl : List Bool} {c : Bool} {rs : List Bool}
    (hh : twRunHalt M f q wl (c :: rs) = true) :
    ArithHaltsFrom A M (winCfgA A q wl c rs Lext Rext) := by
  obtain ⟨_, _, _, path, halted⟩ := OpenTuring.Machine.ListWindow.runHalt_path
    (config := fun q wl bit rest => winCfgA A q wl bit rest Lext Rext)
    (edge := ArithStepA A M) (terminal := ArithHaltsFrom A M)
    (interiorArithStep hPA M Lext Rext) (fun step => by
      obtain ⟨finish, moved, stopped⟩ := twStep_arithSound_halt hPA M Lext Rext step
      exact ⟨finish, arithReach_single hPA moved, stopped⟩) hh
  exact arithHaltsFrom_of_reach hPA (arithReach_of_windowPath hPA M path) halted

/-! ### 3.1 Unary-Block Codes (`onesCodeA`, `fileCodeA`, `revFileCodeA`) and Single-Block Inductions
-/

omit hPA in
/-- Code for `List.replicate m true ++ tail` inside `A`: `(2^m - 1) + 2^m * tail`. -/
noncomputable def onesCodeA (A : Type) [L_arith.Structure A] (m tail : A) : A :=
  addA A (subA A (pow2A A m) (ofNatA A 1)) (mulA A (pow2A A m) tail)

omit hPA in
/-- Left-going unary register file code (`v :: vs ↦ 1^{v+1} 0 ...`). -/
noncomputable def fileCodeA (A : Type) [L_arith.Structure A] : List A → A → A
  | [], tail => tail
  | v :: vs, tail => onesCodeA A (succA A v) (mulA A (ofNatA A 2) (fileCodeA A vs tail))

omit hPA in
/-- Reversed register file code (`(registerBits pre []).reverse ++ tail`, nearest-to-head first). -/
noncomputable def revFileCodeA (A : Type) [L_arith.Structure A] : List A → A → A
  | [], tail => tail
  | v :: vs, tail => revFileCodeA A vs (mulA A (ofNatA A 2) (onesCodeA A (succA A v) tail))

theorem pa_definableFun2_onesCode :
    DefinableFun2 A (fun m tail => onesCodeA A m tail) := by
  unfold onesCodeA
  have hsub : DefinableFun2 A (fun m _ => subA A (pow2A A m) (ofNatA A 1)) :=
    DefinableFun2.app2 (pa_definableFun2_sub hPA)
      (DefinableFun2.comp_left (pa_definableFun1_pow2 hPA)) (DefinableFun2.const (ofNatA A 1))
  have hmul : DefinableFun2 A (fun m tail => mulA A (pow2A A m) tail) :=
    DefinableFun2.app2 DefinableFun2.mul
      (DefinableFun2.comp_left (pa_definableFun1_pow2 hPA)) DefinableFun2.snd
  exact DefinableFun2.app2 DefinableFun2.add hsub hmul

theorem onesCodeA_zero (tail : A) : onesCodeA A (zeroA A) tail = tail := by
  unfold onesCodeA
  have hz : addA A (ofNatA A 1) (zeroA A) = ofNatA A 1 := (basicLaws_of_model hPA).add_zero _
  rw [pa_pow2_zero hPA, pa_sub_eq_of_add_eq hPA hz, pa_one_mul hPA, pa_zero_add hPA]

theorem onesCodeA_succ_left (m tail : A) :
    onesCodeA A (succA A m) tail =
      addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A m tail)) := by
  unfold onesCodeA
  have hp : pow2A A (succA A m) = mulA A (ofNatA A 2) (pow2A A m) := pa_pow2_succ hPA m
  have heq :
    addA A (ofNatA A 1) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (subA A (pow2A A m)
    (ofNatA A 1)))) =
      mulA A (ofNatA A 2) (pow2A A m) := by
    calc addA A (ofNatA A 1) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (subA A (pow2A A m)
      (ofNatA A 1))))
        = addA A (addA A (ofNatA A 1) (ofNatA A 1)) (mulA A (ofNatA A 2) (subA A (pow2A A m)
          (ofNatA A 1))) := by
          rw [pa_add_assoc hPA]
      _ = addA A (mulA A (ofNatA A 2) (ofNatA A 1)) (mulA A (ofNatA A 2) (subA A (pow2A A m)
        (ofNatA A 1))) := by
          rw [(pa_two_mul hPA (ofNatA A 1)).symm]
      _ = mulA A (ofNatA A 2) (addA A (ofNatA A 1) (subA A (pow2A A m) (ofNatA A 1))) := by
          rw [← pa_mul_add hPA]
      _ = mulA A (ofNatA A 2) (pow2A A m) := by
          rw [pa_sub_one_add' hPA (pa_pow2_pos hPA m)]
  have hsub := pa_sub_eq_of_add_eq hPA heq
  rw [hp, hsub, pa_mul_add hPA, pa_mul_assoc hPA, pa_add_assoc hPA]

theorem onesCodeA_succ_right (m tail : A) :
    onesCodeA A (succA A m) tail =
      onesCodeA A m (addA A (ofNatA A 1) (mulA A (ofNatA A 2) tail)) := by
  unfold onesCodeA
  have hp : pow2A A (succA A m) = mulA A (ofNatA A 2) (pow2A A m) := pa_pow2_succ hPA m
  have heq : addA A (ofNatA A 1) (addA A (subA A (pow2A A m) (ofNatA A 1)) (pow2A A m)) =
      mulA A (ofNatA A 2) (pow2A A m) := by
    calc addA A (ofNatA A 1) (addA A (subA A (pow2A A m) (ofNatA A 1)) (pow2A A m))
        = addA A (addA A (ofNatA A 1) (subA A (pow2A A m) (ofNatA A 1))) (pow2A A m) := by
          rw [pa_add_assoc hPA]
      _ = addA A (pow2A A m) (pow2A A m) := by rw [pa_sub_one_add' hPA (pa_pow2_pos hPA m)]
      _ = mulA A (ofNatA A 2) (pow2A A m) := (pa_two_mul hPA _).symm
  have hsub := pa_sub_eq_of_add_eq hPA heq
  rw [hp, hsub, pa_mul_add hPA, pa_mul_one hPA, pa_mul_assoc hPA, pa_add_assoc hPA,
    ← pa_mul_assoc hPA, pa_mul_comm hPA (ofNatA A 2) (pow2A A m), pa_mul_assoc hPA]

theorem onesCodeA_ofNat (k : ℕ) (tail : A) :
    onesCodeA A (ofNatA A k) tail = listCodeA A (List.replicate k true) tail := by
  induction k with
  | zero => rw [ofNat_zero_eq, onesCodeA_zero hPA, List.replicate_zero, listCodeA_nil hPA]
  | succ k ih =>
    change onesCodeA A (succA A (ofNatA A k)) tail = _
    rw [onesCodeA_succ_left hPA, ih, List.replicate_succ, listCodeA_cons hPA]
    rfl

omit hPA in
theorem fileCodeA_append (xs ys : List A) (tail : A) :
    fileCodeA A (xs ++ ys) tail = fileCodeA A xs (fileCodeA A ys tail) := by
  induction xs with
  | nil => rfl
  | cons v vs ih => simp [fileCodeA, ih]

theorem fileCodeA_ofNat (vs : List ℕ) (X : List Bool) :
    fileCodeA A (vs.map (ofNatA A)) (ofNatA A (bits X)) =
      ofNatA A (bits (registerBits vs X)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, fileCodeA, ih, registerBits_cons]
    change onesCodeA A (ofNatA A (v +
      1)) (mulA A (ofNatA A 2) (ofNatA A (bits (registerBits vs X)))) = _
    rw [pa_ofNat_mul hPA, onesCodeA_ofNat hPA,
      show (2 * bits (registerBits vs X)) = bits (false :: registerBits vs X) from by
        simp [bits_cons],
      listCodeA_ofNat hPA, ← bits_append]

/-- Direct step helper on `cfgRC` when right bit is `addA (ofNatA bbit) (2 * R')`. -/
theorem arithStepA_cfgRC_R {N : ℕ} {M : TM N} {q q' : Fin N} {b w : Bool} {L R : A}
    (htr : M.trans q b = Transition.go w .right q') :
    ArithStepA A M
      (cfgRC A q L (addA A (ofNatA A (if b then 1 else 0)) (mulA A (ofNatA A 2) R)))
      (cfgRC A q' (addA A (ofNatA A (if w then 1 else 0)) (mulA A (ofNatA A 2) L)) R) := by
  unfold ArithStepA cfgRC
  simp only [cFstA, cSndA, pa_cUnpair_cPair hPA, pa_mod_two_mul_add hPA, pa_div_two_mul_add hPA]
  right
  exact ⟨q, b, rfl, rfl, by simp [htr, stateToNat]⟩

/-- Direct step helper on `cfgRC` when both `L` and `R` expose their least significant bit. -/
theorem arithStepA_cfgRC_L {N : ℕ} {M : TM N} {q q' : Fin N} {b c w : Bool} {L' R : A}
    (htr : M.trans q c = Transition.go w .left q') :
    ArithStepA A M
      (cfgRC A q (addA A (ofNatA A (if b then 1 else 0)) (mulA A (ofNatA A 2) L'))
        (addA A (ofNatA A (if c then 1 else 0)) (mulA A (ofNatA A 2) R)))
      (cfgRC A q' L'
        (addA A (ofNatA A (if b then 1 else 0))
          (mulA A (ofNatA A 2) (addA A (ofNatA A (if w then 1 else
            0)) (mulA A (ofNatA A 2) R))))) := by
  unfold ArithStepA cfgRC
  simp only [cFstA, cSndA, pa_cUnpair_cPair hPA, pa_mod_two_mul_add hPA, pa_div_two_mul_add hPA]
  right
  refine ⟨q, c, rfl, rfl, ?_⟩
  simp only [htr, stateToNat]

/-- `DefinableFun2 A (fun x y => cfgRC A q (f x y) (g x y))` helper for `pa_induction`. -/
theorem pa_definableFun2_cfgRC {N : ℕ} (q : Fin N) {f g : A → A → A}
    (hf : DefinableFun2 A f) (hg : DefinableFun2 A g) :
    DefinableFun2 A (fun x y => cfgRC A q (f x y) (g x y)) := by
  unfold cfgRC
  exact DefinableFun2.app2 (pa_definableFun2_cPair hPA)
    (DefinableFun2.const (ofNatA A (q.val + 1)))
    (DefinableFun2.app2 (pa_definableFun2_cPair hPA) hf
      (DefinableFun2.app2 (pa_definableFun2_cPair hPA)
        (DefinableFun2.app2 (pa_definableFun2_mod hPA) hg (DefinableFun2.const (ofNatA A 2)))
        (DefinableFun2.app2 (pa_definableFun2_div hPA) hg (DefinableFun2.const (ofNatA A 2)))))

/-- **1. Rightward `1^m` scan in `A`** (`M.trans q true = go true .right q`). -/
theorem arith_scanRight_ones {N : ℕ} (M : TM N) (q : Fin N)
    (hrow : M.trans q true = Transition.go true .right q) (m : A) :
    ∀ L R : A,
      ArithReach A M (cfgRC A q L (onesCodeA A m R)) (cfgRC A q (onesCodeA A m L) R) := by
  intro L R
  have hdef : Definable1 A (fun k => ∀ L₀ : A,
      ArithReach A M (cfgRC A q L₀ (onesCodeA A k R)) (cfgRC A q (onesCodeA A k L₀) R)) := by
    refine Definable1.all (Definable2.app2 (pa_definable2_arithReach hPA M) ?_ ?_)
    · exact pa_definableFun2_cfgRC hPA q DefinableFun2.snd
        (DefinableFun2.app2 (pa_definableFun2_onesCode hPA)
          DefinableFun2.fst (DefinableFun2.const R))
    · exact pa_definableFun2_cfgRC hPA q (pa_definableFun2_onesCode hPA)
        (DefinableFun2.const R)
  have hfor : ∀ L₀ : A,
      ArithReach A M (cfgRC A q L₀ (onesCodeA A m R)) (cfgRC A q (onesCodeA A m L₀) R) := by
    refine pa_induction hPA (P := fun k => ∀ L₀ : A,
      ArithReach A M (cfgRC A q L₀ (onesCodeA A k R)) (cfgRC A q (onesCodeA A k L₀) R)) hdef ?_ ?_ m
    · intro L₀; simp only [onesCodeA_zero hPA]; exact arithReach_refl hPA M _
    · intro k ih L₀
      rw [onesCodeA_succ_left hPA, onesCodeA_succ_right hPA]
      have hstep : ArithStepA A M
          (cfgRC A q L₀ (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A k R))))
          (cfgRC A q (addA A (ofNatA A 1) (mulA A (ofNatA A 2) L₀)) (onesCodeA A k R)) := by
        simpa using arithStepA_cfgRC_R hPA (L := L₀) (R := onesCodeA A k R) hrow
      exact arithReach_trans hPA (arithReach_single hPA hstep)
        (ih (addA A (ofNatA A 1) (mulA A (ofNatA A 2) L₀)))
  exact hfor L

/-- **2. Leftward `1^m` scan in `A`** (`M.trans q true = go true .left q`). -/
theorem arith_scanLeft_ones {N : ℕ} (M : TM N) (q : Fin N)
    (hrow : M.trans q true = Transition.go true .left q) (m : A) :
    ∀ L R : A,
      ArithReach A M
        (cfgRC A q (onesCodeA A m L) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R)))
        (cfgRC A q L (onesCodeA A m (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R)))) := by
  intro L R
  have hdef : Definable1 A (fun k => ∀ R₀ : A,
      ArithReach A M
        (cfgRC A q (onesCodeA A k L) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R₀)))
        (cfgRC A q L (onesCodeA A k (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R₀))))) := by
    refine Definable1.all (Definable2.app2 (pa_definable2_arithReach hPA M) ?_ ?_)
    · exact pa_definableFun2_cfgRC hPA q
        (DefinableFun2.app2 (pa_definableFun2_onesCode hPA)
          DefinableFun2.fst (DefinableFun2.const L))
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
          (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const
            (ofNatA A 2)) DefinableFun2.snd))
    · exact pa_definableFun2_cfgRC hPA q (DefinableFun2.const L)
        (DefinableFun2.app2 (pa_definableFun2_onesCode hPA) DefinableFun2.fst
          (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
            (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const
              (ofNatA A 2)) DefinableFun2.snd)))
  have hfor : ∀ R₀ : A,
      ArithReach A M
        (cfgRC A q (onesCodeA A m L) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R₀)))
        (cfgRC A q L (onesCodeA A m (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R₀)))) := by
    refine pa_induction hPA (P := fun k => ∀ R₀ : A,
      ArithReach A M
        (cfgRC A q (onesCodeA A k L) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R₀)))
        (cfgRC A q L (onesCodeA A k (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R₀))))) hdef ?_ ?_ m
    · intro R₀; simp only [onesCodeA_zero hPA]; exact arithReach_refl hPA M _
    · intro k ih R₀
      rw [onesCodeA_succ_left hPA, onesCodeA_succ_right hPA]
      have hstep : ArithStepA A M
          (cfgRC A q (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A k L)))
            (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R₀)))
          (cfgRC A q (onesCodeA A k L)
            (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (addA A (ofNatA A 1)
              (mulA A (ofNatA A 2) R₀))))) := by
        simpa using arithStepA_cfgRC_L hPA (b := true) (c := true) (w := true) hrow
      exact arithReach_trans hPA (arithReach_single hPA hstep)
        (ih (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R₀)))
  exact hfor R

/-- **3. Universal 4-state `bubbleZeroRight` across `1^m` in `A`** (shared by `INC` and `DEC > 0`).
-/
theorem arith_bubbleZeroRight_ones {N : ℕ} (M : TM N)
    (retS gateArith copy1 delTest : Fin N)
    (hretS0 : M.trans retS false = Transition.go false .right gateArith)
    (hretS1 : M.trans retS true = Transition.go true .left retS)
    (hgate1 : M.trans gateArith true = Transition.go true .left copy1)
    (hcopy1_0 : M.trans copy1 false = Transition.go true .right delTest)
    (hdelT1 : M.trans delTest true = Transition.go false .right retS)
    (m : A) :
    ∀ L_rest R_rest : A,
      ArithReach A M
        (cfgRC A retS (mulA A (ofNatA A 2) L_rest) (onesCodeA A m R_rest))
        (cfgRC A retS (mulA A (ofNatA A 2) (onesCodeA A m L_rest)) R_rest) := by
  intro L_rest R_rest
  have hdef : Definable1 A (fun k => ∀ L₀ : A,
      ArithReach A M
        (cfgRC A retS (mulA A (ofNatA A 2) L₀) (onesCodeA A k R_rest))
        (cfgRC A retS (mulA A (ofNatA A 2) (onesCodeA A k L₀)) R_rest)) := by
    refine Definable1.all (Definable2.app2 (pa_definable2_arithReach hPA M) ?_ ?_)
    · exact pa_definableFun2_cfgRC hPA retS
        (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const (ofNatA A 2)) DefinableFun2.snd)
        (DefinableFun2.app2 (pa_definableFun2_onesCode hPA)
          DefinableFun2.fst (DefinableFun2.const R_rest))
    · exact pa_definableFun2_cfgRC hPA retS
        (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const (ofNatA A 2))
          (pa_definableFun2_onesCode hPA))
        (DefinableFun2.const R_rest)
  have hfor : ∀ L₀ : A,
      ArithReach A M
        (cfgRC A retS (mulA A (ofNatA A 2) L₀) (onesCodeA A m R_rest))
        (cfgRC A retS (mulA A (ofNatA A 2) (onesCodeA A m L₀)) R_rest) := by
    refine pa_induction hPA (P := fun k => ∀ L₀ : A,
      ArithReach A M
        (cfgRC A retS (mulA A (ofNatA A 2) L₀) (onesCodeA A k R_rest))
        (cfgRC A retS (mulA A (ofNatA A 2) (onesCodeA A k L₀)) R_rest)) hdef ?_ ?_ m
    · intro L₀; simp only [onesCodeA_zero hPA]; exact arithReach_refl hPA M _
    · intro k ih L₀
      rw [onesCodeA_succ_left hPA, onesCodeA_succ_right hPA]
      set X := onesCodeA A k R_rest
      have hL0 : mulA A (ofNatA A 2) L₀ = addA A (ofNatA A 0) (mulA A (ofNatA A 2) L₀) :=
        (pa_zero_add hPA _).symm
      have hs1 := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
        (L' := L₀) (R := X) hretS1
      have hs2 := arithStepA_cfgRC_R hPA (L := L₀)
        (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) X)) hretS0
      have hs3 := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
        (L' := L₀) (R := X) hgate1
      have hs4 := arithStepA_cfgRC_R hPA (L := L₀)
        (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) X)) hcopy1_0
      have hs5 := arithStepA_cfgRC_R hPA (L := addA A (ofNatA A 1) (mulA A (ofNatA A 2) L₀))
        (R := X) hdelT1
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1 hs2 hs3 hs4 hs5
      rw [← hL0] at hs1 hs2 hs3
      have h5 : ArithReach A M
          (cfgRC A retS (mulA A (ofNatA A 2) L₀) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) X)))
          (cfgRC A retS (mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) L₀))) X) :=
            by
        have h12 := arithReach_trans hPA (arithReach_single hPA hs1) (arithReach_single hPA hs2)
        have h13 := arithReach_trans hPA h12 (arithReach_single hPA hs3)
        have h14 := arithReach_trans hPA h13 (arithReach_single hPA hs4)
        simpa [ofNat_zero_eq,
          pa_zero_add hPA] using arithReach_trans hPA h14 (arithReach_single hPA hs5)
      exact arithReach_trans hPA h5 (ih (addA A (ofNatA A 1) (mulA A (ofNatA A 2) L₀)))
  exact hfor L_rest

/-- Helper: `mulA 2 (mulA 2 x) = mulA 4 x` and `addA 0 (mulA 2 x) = mulA 2 x`. -/
private theorem pa_two_mul_two (x : A) :
    mulA A (ofNatA A 2) (mulA A (ofNatA A 2) x) = mulA A (ofNatA A 4) x := by
  rw [← pa_mul_assoc hPA, pa_ofNat_mul hPA]

/-- **Chain scan across `pre : List A` in `A`**: `chain (pre.length + 1) → chain 0`. -/
theorem arith_chainScan {N : ℕ} (M : TM N) (chain : ℕ → Fin N) (maxJ : ℕ)
    (h0 : ∀ j, 1 ≤ j → j ≤ maxJ → M.trans (chain j) false = Transition.go false .left (chain (j - 1)))
    (h1 : ∀ j, 1 ≤ j → j ≤ maxJ → M.trans (chain j) true = Transition.go true .left (chain j))
    (pre : List A) (hbound : pre.length + 1 ≤ maxJ) (nextCur : Bool) (L_tail R : A) :
    ArithReach A M
      (cfgRC A (chain (pre.length + 1))
        (fileCodeA A pre (addA A (ofNatA A (if nextCur then 1 else
          0)) (mulA A (ofNatA A 2) L_tail)))
        (mulA A (ofNatA A 2) R))
      (cfgRC A (chain 0) L_tail
        (addA A (ofNatA A (if nextCur then 1 else 0))
          (mulA A (ofNatA A 2) (revFileCodeA A pre (mulA A (ofNatA A 2) R))))) := by
  induction pre generalizing L_tail R with
  | nil =>
    have htr := h0 1 (by omega) (by omega)
    have hL :
      fileCodeA A [] (addA A (ofNatA A (if nextCur then 1 else 0)) (mulA A (ofNatA A 2) L_tail)) =
        addA A (ofNatA A (if nextCur then 1 else 0)) (mulA A (ofNatA A 2) L_tail) := rfl
    have hR : mulA A (ofNatA A 2) R = addA A (ofNatA A 0) (mulA A (ofNatA A 2) R) :=
      (pa_zero_add hPA _).symm
    rw [hL, hR]
    simpa [revFileCodeA, ofNat_zero_eq, pa_zero_add hPA] using
      arithReach_single hPA (arithStepA_cfgRC_L hPA (b := nextCur) (c := false) (w := false) htr)
  | cons v vs ih =>
    have htr0 := h0 (vs.length + 2) (by omega) (by simp only [List.length_cons] at hbound; omega)
    have htr1 := h1 (vs.length + 1) (by omega) (by simp only [List.length_cons] at hbound; omega)
    set L_in :=
      fileCodeA A vs (addA A (ofNatA A (if nextCur then 1 else 0)) (mulA A (ofNatA A 2) L_tail))
    have hfile :
      fileCodeA A (v :: vs) (addA A (ofNatA A (if nextCur then 1 else
      0)) (mulA A (ofNatA A 2) L_tail)) =
        addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A v (mulA A (ofNatA A 2) L_in))) := by
      simp [fileCodeA, onesCodeA_succ_left hPA, L_in]
    have hs1 : ArithStepA A M
        (cfgRC A (chain (vs.length + 2))
          (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A v (mulA A (ofNatA A 2) L_in))))
          (addA A (ofNatA A 0) (mulA A (ofNatA A 2) R)))
        (cfgRC A (chain (vs.length + 1))
          (onesCodeA A v (mulA A (ofNatA A 2) L_in))
          (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) R)))) := by
      simpa [ofNat_zero_eq, pa_zero_add hPA] using
        arithStepA_cfgRC_L hPA (b := true) (c := false) (w := false) htr0
    have hs2 := arith_scanLeft_ones hPA M (chain (vs.length + 1)) htr1 v
      (mulA A (ofNatA A 2) L_in) (mulA A (ofNatA A 2) R)
    have hs3 : ArithStepA A M
        (cfgRC A (chain (vs.length + 1))
          (addA A (ofNatA A 0) (mulA A (ofNatA A 2) L_in))
          (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A v (mulA A (ofNatA A 2) R)))))
        (cfgRC A (chain (vs.length + 1)) L_in
          (mulA A (ofNatA A 2) (onesCodeA A (succA A v) (mulA A (ofNatA A 2) R)))) := by
      have hs3' := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
        (L' := L_in) (R := onesCodeA A v (mulA A (ofNatA A 2) R)) htr1
      simpa [Bool.false_eq_true, ↓reduceIte, ofNat_zero_eq, pa_zero_add hPA,
        onesCodeA_succ_left hPA] using hs3'
    have hs2' : ArithReach A M
        (cfgRC A (chain (vs.length + 1))
          (onesCodeA A v (mulA A (ofNatA A 2) L_in))
          (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) R))))
        (cfgRC A (chain (vs.length + 1))
          (addA A (ofNatA A 0) (mulA A (ofNatA A 2) L_in))
          (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A v (mulA A (ofNatA A 2) R))))) := by
      rw [← onesCodeA_succ_right hPA, onesCodeA_succ_left hPA] at hs2
      simpa [ofNat_zero_eq, pa_zero_add hPA] using hs2
    have h4 := ih (by simp only [List.length_cons] at hbound; omega) L_tail
      (onesCodeA A (succA A v) (mulA A (ofNatA A 2) R))
    simp only [List.length_cons, revFileCodeA]
    have hR0 : mulA A (ofNatA A 2) R = addA A (ofNatA A 0) (mulA A (ofNatA A 2) R) :=
      (pa_zero_add hPA _).symm
    conv_lhs => rw [hfile, hR0]
    exact arithReach_trans hPA (arithReach_single hPA hs1)
      (arithReach_trans hPA hs2' (arithReach_trans hPA (arithReach_single hPA hs3) h4))

/-- **Universal `bubbleZeroRight` across `revFileCodeA pre`** (shared by `INC` and `DEC > 0`). -/
theorem arith_bubbleZeroRight_revFile {N : ℕ} (M : TM N)
    (retS gateArith copy1 delTest : Fin N)
    (hretS0 : M.trans retS false = Transition.go false .right gateArith)
    (hretS1 : M.trans retS true = Transition.go true .left retS)
    (hgate1 : M.trans gateArith true = Transition.go true .left copy1)
    (hcopy1_0 : M.trans copy1 false = Transition.go true .right delTest)
    (hdelT1 : M.trans delTest true = Transition.go false .right retS)
    (pre : List A) (L_rest R_rest : A) :
    ArithReach A M
      (cfgRC A retS (mulA A (ofNatA A 2) L_rest) (revFileCodeA A pre R_rest))
      (cfgRC A retS (mulA A (ofNatA A 2) (fileCodeA A pre L_rest)) R_rest) := by
  induction pre generalizing L_rest R_rest with
  | nil => exact arithReach_refl hPA M _
  | cons v vs ih =>
    simp only [revFileCodeA, fileCodeA]
    have h1 := ih L_rest (mulA A (ofNatA A 2) (onesCodeA A (succA A v) R_rest))
    -- Cross `0 :: 1` (4 steps) on `L = 2 * fileCodeA vs L_rest`, `R = 2 * (1 + 2 * onesCodeA v
    -- R_rest)`
    set Lmid := fileCodeA A vs L_rest
    set Rmid := onesCodeA A v R_rest
    have hsep : ArithReach A M
        (cfgRC A retS (mulA A (ofNatA A 2) Lmid)
          (mulA A (ofNatA A 2) (onesCodeA A (succA A v) R_rest)))
        (cfgRC A retS (mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 4) Lmid)))
          Rmid) := by
      rw [onesCodeA_succ_left hPA]
      have hR0 : mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rmid)) =
          addA A (ofNatA A 0) (mulA A (ofNatA A 2) (addA A (ofNatA A 1)
            (mulA A (ofNatA A 2) Rmid))) :=
        (pa_zero_add hPA _).symm
      have hs1 := arithStepA_cfgRC_R hPA (L := mulA A (ofNatA A 2) Lmid)
        (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rmid)) hretS0
      have hs2 := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
        (L' := mulA A (ofNatA A 2) Lmid) (R := Rmid) hgate1
      have hs3 := arithStepA_cfgRC_R hPA
        (L := mulA A (ofNatA A 2) Lmid)
        (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rmid)) hcopy1_0
      have hs4 := arithStepA_cfgRC_R hPA
        (L := addA A (ofNatA A 1) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) Lmid)))
        (R := Rmid) hdelT1
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1 hs2 hs3 hs4
      rw [← hR0] at hs1
      have h12 := arithReach_trans hPA (arithReach_single hPA hs1) (arithReach_single hPA hs2)
      have h13 := arithReach_trans hPA h12 (arithReach_single hPA hs3)
      simpa [ofNat_zero_eq, pa_zero_add hPA, pa_two_mul_two hPA] using
        arithReach_trans hPA h13 (arithReach_single hPA hs4)
    have hones := arith_bubbleZeroRight_ones hPA M retS gateArith copy1 delTest
      hretS0 hretS1 hgate1 hcopy1_0 hdelT1 v
      (addA A (ofNatA A 1) (mulA A (ofNatA A 4) Lmid)) R_rest
    have hfile_eq : onesCodeA A v (addA A (ofNatA A 1) (mulA A (ofNatA A 4) Lmid)) =
        onesCodeA A (succA A v) (mulA A (ofNatA A 2) Lmid) := by
      rw [onesCodeA_succ_right hPA, pa_two_mul_two hPA]
    rw [hfile_eq] at hones
    exact arithReach_trans hPA h1 (arithReach_trans hPA hsep hones)

/-- Inductive safe right-tape segment (`00`-free and ending in `1` when nonempty) mirroring
`SafeRight` inside an arbitrary arithmetic model `A ⊨ PA`. -/
inductive SafeSegA (A : Type) : Type
  | nil : SafeSegA A
  | ones : A → SafeSegA A → SafeSegA A
  | zeroOne : SafeSegA A → SafeSegA A
  | revFile : List A → SafeSegA A → SafeSegA A

namespace SafeSegA

omit hPA in
/-- Right-to-left (left-tape) encoding `xs.reverse ++ tail`. -/
noncomputable def fwdCode (A : Type) [L_arith.Structure A] : SafeSegA A → A → A
  | .nil, tail => tail
  | .ones m s, tail => fwdCode A s (onesCodeA A m tail)
  | .zeroOne s, tail =>
    fwdCode A s (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) tail)))
  | .revFile vs s, tail => fwdCode A s (fileCodeA A vs tail)

omit hPA in
/-- Left-to-right (right-tape) encoding `xs ++ tail`. -/
noncomputable def revCode (A : Type) [L_arith.Structure A] : SafeSegA A → A → A
  | .nil, tail => tail
  | .ones m s, tail => onesCodeA A m (revCode A s tail)
  | .zeroOne s, tail =>
    mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (revCode A s tail)))
  | .revFile vs s, tail => revFileCodeA A vs (revCode A s tail)

end SafeSegA

/-- **Universal `bubbleZeroRight` across any `SafeSegA A`**. -/
theorem arith_bubbleZeroRight_safeSeg {N : ℕ} (M : TM N)
    (retS gateArith copy1 delTest : Fin N)
    (hretS0 : M.trans retS false = Transition.go false .right gateArith)
    (hretS1 : M.trans retS true = Transition.go true .left retS)
    (hgate1 : M.trans gateArith true = Transition.go true .left copy1)
    (hcopy1_0 : M.trans copy1 false = Transition.go true .right delTest)
    (hdelT1 : M.trans delTest true = Transition.go false .right retS)
    (seg : SafeSegA A) (L_rest R_rest : A) :
    ArithReach A M
      (cfgRC A retS (mulA A (ofNatA A 2) L_rest) (seg.revCode A R_rest))
      (cfgRC A retS (mulA A (ofNatA A 2) (seg.fwdCode A L_rest)) R_rest) := by
  induction seg generalizing L_rest R_rest with
  | nil => exact arithReach_refl hPA M _
  | ones m s ih =>
    simp only [SafeSegA.revCode, SafeSegA.fwdCode]
    have h1 := arith_bubbleZeroRight_ones hPA M retS gateArith copy1 delTest
      hretS0 hretS1 hgate1 hcopy1_0 hdelT1 m L_rest (s.revCode A R_rest)
    exact arithReach_trans hPA h1 (ih (onesCodeA A m L_rest) R_rest)
  | zeroOne s ih =>
    simp only [SafeSegA.revCode, SafeSegA.fwdCode]
    have hR0 :
      mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (s.revCode A R_rest))) =
        addA A (ofNatA A 0) (mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2)
          (s.revCode A R_rest)))) :=
      (pa_zero_add hPA _).symm
    have hs1 := arithStepA_cfgRC_R hPA (L := mulA A (ofNatA A 2) L_rest)
      (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) (s.revCode A R_rest))) hretS0
    have hs2 := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
      (L' := mulA A (ofNatA A 2) L_rest) (R := s.revCode A R_rest) hgate1
    have hs3 := arithStepA_cfgRC_R hPA (L := mulA A (ofNatA A 2) L_rest)
      (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) (s.revCode A R_rest))) hcopy1_0
    have hs4 := arithStepA_cfgRC_R hPA
      (L := addA A (ofNatA A 1) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) L_rest)))
      (R := s.revCode A R_rest) hdelT1
    simp only [Bool.false_eq_true, ↓reduceIte] at hs1 hs2 hs3 hs4
    rw [← hR0] at hs1
    have h12 := arithReach_trans hPA (arithReach_single hPA hs1) (arithReach_single hPA hs2)
    have h13 := arithReach_trans hPA h12 (arithReach_single hPA hs3)
    have h4 : ArithReach A M
        (cfgRC A retS (mulA A (ofNatA A 2) L_rest)
          (mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (s.revCode A R_rest)))))
        (cfgRC A retS (mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2)
          (mulA A (ofNatA A 2) L_rest))))
          (s.revCode A R_rest)) := by
      simpa [ofNat_zero_eq,
        pa_zero_add hPA] using arithReach_trans hPA h13 (arithReach_single hPA hs4)
    exact arithReach_trans hPA h4 (ih _ R_rest)
  | revFile vs s ih =>
    simp only [SafeSegA.revCode, SafeSegA.fwdCode]
    have h1 := arith_bubbleZeroRight_revFile hPA M retS gateArith copy1 delTest
      hretS0 hretS1 hgate1 hcopy1_0 hdelT1 vs L_rest (s.revCode A R_rest)
    exact arithReach_trans hPA h1 (ih (fileCodeA A vs L_rest) R_rest)

/-- **Zero-branch rightward scan in `retZ` across `revFileCodeA pre` (`retZ → retZ`)**. -/
theorem arith_decZeroScan_revFile {N : ℕ} (M : TM N)
    (retZ delBegin delTest : Fin N)
    (hretZ0 : M.trans retZ false = Transition.go false .right delBegin)
    (hretZ1 : M.trans retZ true = Transition.go true .right retZ)
    (hdelB1 : M.trans delBegin true = Transition.go true .left delTest)
    (hdelT0 : M.trans delTest false = Transition.go false .right retZ)
    (pre : List A) (L_rest R_rest : A) :
    ArithReach A M
      (cfgRC A retZ L_rest (revFileCodeA A pre R_rest))
      (cfgRC A retZ (fileCodeA A pre L_rest) R_rest) := by
  induction pre generalizing L_rest R_rest with
  | nil => exact arithReach_refl hPA M _
  | cons v vs ih =>
    simp only [revFileCodeA, fileCodeA]
    have h1 := ih L_rest (mulA A (ofNatA A 2) (onesCodeA A (succA A v) R_rest))
    set Lmid := fileCodeA A vs L_rest
    set Rmid := onesCodeA A v R_rest
    -- Cross `0 :: 1` (3 steps): `retZ(0->R,delBegin)` -> `delBegin(1->L,delTest)` ->
    -- `delTest(0->R,retZ)`
    have hsep : ArithReach A M
        (cfgRC A retZ Lmid (mulA A (ofNatA A 2) (onesCodeA A (succA A v) R_rest)))
        (cfgRC A retZ (addA A (ofNatA A 0) (mulA A (ofNatA A 2) Lmid)) (onesCodeA A
          (succA A v) R_rest)) := by
      rw [onesCodeA_succ_left hPA]
      have hR0 : mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rmid)) =
          addA A (ofNatA A 0) (mulA A (ofNatA A 2) (addA A (ofNatA A 1)
            (mulA A (ofNatA A 2) Rmid))) :=
        (pa_zero_add hPA _).symm
      have hs1 := arithStepA_cfgRC_R hPA (L := Lmid)
        (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rmid)) hretZ0
      have hs2 := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
        (L' := Lmid) (R := Rmid) hdelB1
      have hs3 := arithStepA_cfgRC_R hPA (L := Lmid)
        (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rmid)) hdelT0
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1 hs2 hs3
      rw [← hR0] at hs1
      have h12 := arithReach_trans hPA (arithReach_single hPA hs1) (arithReach_single hPA hs2)
      exact arithReach_trans hPA h12 (arithReach_single hPA hs3)
    -- Scan right across `v + 1` ones in `retZ`
    have hscan := arith_scanRight_ones hPA M retZ hretZ1 (succA A v)
      (addA A (ofNatA A 0) (mulA A (ofNatA A 2) Lmid)) R_rest
    rw [ofNat_zero_eq, pa_zero_add hPA] at hsep hscan
    exact arithReach_trans hPA h1 (arithReach_trans hPA hsep hscan)

/-- **Zero-branch rightward return (`retZ`, `delBegin`, `delTest`) across `1 :: revFileCodeA pre`**
to `readZero`. -/
theorem arith_decZeroReturn {N : ℕ} (M : TM N)
    (retZ delBegin delTest readZero : Fin N)
    (hretZ0 : M.trans retZ false = Transition.go false .right delBegin)
    (hretZ1 : M.trans retZ true = Transition.go true .right retZ)
    (hdelB0 : M.trans delBegin false = Transition.go false .right readZero)
    (hdelB1 : M.trans delBegin true = Transition.go true .left delTest)
    (hdelT0 : M.trans delTest false = Transition.go false .right retZ)
    (pre : List A) (L_rest R_tail : A) :
    ArithReach A M
      (cfgRC A retZ L_rest (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (revFileCodeA A pre
        (mulA A (ofNatA A 4) R_tail)))))
      (cfgRC A readZero (mulA A (ofNatA A 4) (fileCodeA A pre (addA A (ofNatA A 1)
        (mulA A (ofNatA A 2) L_rest)))) R_tail) := by
  have hs0 := arithStepA_cfgRC_R hPA (L := L_rest)
    (R := revFileCodeA A pre (mulA A (ofNatA A 4) R_tail)) hretZ1
  have hscan := arith_decZeroScan_revFile hPA M retZ delBegin delTest
    hretZ0 hretZ1 hdelB1 hdelT0 pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2) L_rest)) (mulA A
      (ofNatA A 4) R_tail)
  set Lend := fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2) L_rest))
  have hs1 := arithStepA_cfgRC_R hPA (L := Lend) (R := mulA A (ofNatA A 2) R_tail) hretZ0
  have hs2 := arithStepA_cfgRC_R hPA (L := mulA A (ofNatA A 2) Lend) (R := R_tail) hdelB0
  have hs1' : ArithReach A M
      (cfgRC A retZ Lend (mulA A (ofNatA A 4) R_tail))
      (cfgRC A delBegin (mulA A (ofNatA A 2) Lend) (mulA A (ofNatA A 2) R_tail)) := by
    have h4 : mulA A (ofNatA A 4) R_tail =
        addA A (ofNatA A 0) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) R_tail)) := by
      rw [ofNat_zero_eq, pa_zero_add hPA, pa_two_mul_two hPA]
    have h2 : mulA A (ofNatA A 2) Lend =
        addA A (ofNatA A 0) (mulA A (ofNatA A 2) Lend) :=
      (by rw [ofNat_zero_eq, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
    rw [h4, h2]
    exact arithReach_single hPA (by simpa using hs1)
  have hs2' : ArithReach A M
      (cfgRC A delBegin (mulA A (ofNatA A 2) Lend) (mulA A (ofNatA A 2) R_tail))
      (cfgRC A readZero (mulA A (ofNatA A 4) Lend) R_tail) := by
    have h2 : mulA A (ofNatA A 2) R_tail =
        addA A (ofNatA A 0) (mulA A (ofNatA A 2) R_tail) :=
      (by rw [ofNat_zero_eq, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
    have h4 : mulA A (ofNatA A 4) Lend =
        addA A (ofNatA A 0) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) Lend)) := by
      rw [ofNat_zero_eq, pa_zero_add hPA, pa_two_mul_two hPA]
    rw [h2, h4]
    exact arithReach_single hPA (by simpa using hs2)
  exact arithReach_trans hPA (arithReach_single hPA (by simpa using hs0))
    (arithReach_trans hPA hscan (arithReach_trans hPA hs1' hs2'))

private theorem pa_div_zero_two : divA A (zeroA A) (ofNatA A 2) = zeroA A := by
  have heq : zeroA A = addA A (mulA A (ofNatA A 2) (zeroA A)) (zeroA A) := by
    rw [(basicLaws_of_model hPA).mul_zero, pa_zero_add hPA]
  have hlt : ltA A (zeroA A) (ofNatA A 2) := by
    rw [← ofNat_zero_eq]; exact (pa_ofNat_lt_iff hPA).mpr (by decide)
  exact (pa_div_eq_of_eq_mul_add hPA (pa_two_ne_zero hPA) heq hlt).1

private theorem pa_mod_zero_two : modA A (zeroA A) (ofNatA A 2) = zeroA A := by
  have heq : zeroA A = addA A (mulA A (ofNatA A 2) (zeroA A)) (zeroA A) := by
    rw [(basicLaws_of_model hPA).mul_zero, pa_zero_add hPA]
  have hlt : ltA A (zeroA A) (ofNatA A 2) := by
    rw [← ofNat_zero_eq]; exact (pa_ofNat_lt_iff hPA).mpr (by decide)
  exact (pa_div_eq_of_eq_mul_add hPA (pa_two_ne_zero hPA) heq hlt).2

private theorem pa_mod_two_cases (x : A) :
    ∃ b : Bool, modA A x (ofNatA A 2) = ofNatA A (if b then 1 else 0) := by
  have hlt : ltA A (modA A x (ofNatA A 2)) (ofNatA A 2) :=
    pa_mod_lt hPA x (ofNatA A 2) (pa_two_ne_zero hPA)
  rcases pa_lt_ofNat_cases hPA hlt with ⟨k, hk, heq⟩
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact ⟨false, heq⟩
  · exact ⟨true, heq⟩

private theorem pa_divMod_two_eq (x : A) :
    x = addA A (modA A x (ofNatA A 2)) (mulA A (ofNatA A 2) (divA A x (ofNatA A 2))) := by
  rw [pa_add_comm hPA]
  exact pa_div_add_mod hPA x (ofNatA A 2) (pa_two_ne_zero hPA)

/-- **Leftward Copy-Shift + Return Bubble (`copy0`, `copy1`, `delTest`, `retS`, `gateArith`)**
used by `INC` inside any `A ⊨ PA`. Shifts `post` left 1 cell and bubbles back to `readSuccess`. -/
theorem arith_copyShiftAndReturn {N : ℕ} (M : TM N)
    (copy0 copy1 delTest retS gateArith readSuccess : Fin N)
    (hcopy0_0 : M.trans copy0 false = Transition.go true .left copy1)
    (hcopy0_1 : M.trans copy0 true = Transition.go true .left copy0)
    (hcopy1_0 : M.trans copy1 false = Transition.go true .right delTest)
    (hcopy1_1 : M.trans copy1 true = Transition.go false .left copy0)
    (hdelT1 : M.trans delTest true = Transition.go false .right retS)
    (hretS0 : M.trans retS false = Transition.go false .right gateArith)
    (hretS1 : M.trans retS true = Transition.go true .left retS)
    (hgate0 : M.trans gateArith false = Transition.go true .right readSuccess)
    (hgate1 : M.trans gateArith true = Transition.go true .left copy1)
    (post : List A) (seg : SafeSegA A) (R_tail : A) :
    ArithReach A M
      (cfgRC A copy1 (divA A (fileCodeA A post (zeroA A)) (ofNatA A 2))
        (addA A (modA A (fileCodeA A post (zeroA A)) (ofNatA A 2))
          (mulA A (ofNatA A 2)
            (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (seg.revCode A
              (mulA A (ofNatA A 4) R_tail)))))))
      (cfgRC A readSuccess
        (addA A (ofNatA A 1)
          (mulA A (ofNatA A 8)
            (seg.fwdCode A (addA A (ofNatA A 1) (mulA A (ofNatA A 4) (fileCodeA A post
              (zeroA A)))))))
        R_tail) := by
  induction post generalizing seg with
  | nil =>
    simp only [fileCodeA]
    rw [pa_div_zero_two hPA, pa_mod_zero_two hPA, (basicLaws_of_model hPA).mul_zero, (basicLaws_of_model hPA).add_zero, ← ofNat_zero_eq]
    set R1 := addA A (ofNatA A 1) (mulA A (ofNatA A 2) (seg.revCode A (mulA A (ofNatA A 4) R_tail)))
    have hs1 : ArithStepA A M
        (cfgRC A copy1 (zeroA A) (addA A (ofNatA A 0) (mulA A (ofNatA A 2) R1)))
        (cfgRC A delTest (ofNatA A 1) R1) := by
      simpa [ofNat_zero_eq, (basicLaws_of_model hPA).mul_zero, (basicLaws_of_model hPA).add_zero] using
        arithStepA_cfgRC_R hPA (b := false) (w := true) (L := zeroA A) (R := R1) hcopy1_0
    have hs2 : ArithStepA A M
        (cfgRC A delTest (ofNatA A 1) R1)
        (cfgRC A retS (mulA A (ofNatA A 2) (ofNatA A 1)) (seg.revCode A
          (mulA A (ofNatA A 4) R_tail))) := by
      simpa [R1, ofNat_zero_eq, pa_zero_add hPA] using
        arithStepA_cfgRC_R hPA (b := true) (w := false) (L := ofNatA A 1)
          (R := seg.revCode A (mulA A (ofNatA A 4) R_tail)) hdelT1
    have hbub := arith_bubbleZeroRight_safeSeg hPA M retS gateArith copy1 delTest
      hretS0 hretS1 hgate1 hcopy1_0 hdelT1 seg (ofNatA A 1) (mulA A (ofNatA A 4) R_tail)
    set Lbub := seg.fwdCode A (ofNatA A 1)
    have hs3 : ArithStepA A M
        (cfgRC A retS (mulA A (ofNatA A 2) Lbub) (mulA A (ofNatA A 4) R_tail))
        (cfgRC A gateArith (mulA A (ofNatA A 4) Lbub) (mulA A (ofNatA A 2) R_tail)) := by
      have h4R : mulA A (ofNatA A 4) R_tail =
          addA A (ofNatA A 0) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) R_tail)) := by
        rw [ofNat_zero_eq, pa_zero_add hPA, pa_two_mul_two hPA]
      have hs3' := arithStepA_cfgRC_R hPA (b := false) (w := false)
        (L := mulA A (ofNatA A 2) Lbub) (R := mulA A (ofNatA A 2) R_tail) hretS0
      rw [h4R]; simpa [ofNat_zero_eq, pa_zero_add hPA, pa_two_mul_two hPA] using hs3'
    have hs4 : ArithStepA A M
        (cfgRC A gateArith (mulA A (ofNatA A 4) Lbub) (mulA A (ofNatA A 2) R_tail))
        (cfgRC A readSuccess (addA A (ofNatA A 1) (mulA A (ofNatA A 8) Lbub)) R_tail) := by
      have h2R : mulA A (ofNatA A 2) R_tail = addA A (ofNatA A 0) (mulA A (ofNatA A 2) R_tail) := by
        rw [ofNat_zero_eq, pa_zero_add hPA]
      have h8L : mulA A (ofNatA A 2) (mulA A (ofNatA A 4) Lbub) = mulA A (ofNatA A 8) Lbub := by
        rw [← pa_mul_assoc hPA, pa_ofNat_mul hPA]
      have hs4' := arithStepA_cfgRC_R hPA (b := false) (w := true)
        (L := mulA A (ofNatA A 4) Lbub) (R := R_tail) hgate0
      rw [h2R]; simpa [h8L] using hs4'
    exact arithReach_trans hPA (arithReach_single hPA hs1)
      (arithReach_trans hPA (arithReach_single hPA hs2)
        (arithReach_trans hPA hbub (arithReach_trans hPA (arithReach_single hPA hs3)
          (arithReach_single hPA hs4))))
  | cons p post' ih =>
    set F' := fileCodeA A post' (zeroA A)
    have hF : fileCodeA A (p :: post') (zeroA A) =
        addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A p (mulA A (ofNatA A 2) F'))) := by
      simp only [fileCodeA, onesCodeA_succ_left hPA, F']
    have hdiv : divA A (fileCodeA A (p :: post') (zeroA A)) (ofNatA A 2) =
        onesCodeA A p (mulA A (ofNatA A 2) F') := by
      rw [hF]; simpa using pa_div_two_mul_add hPA true (onesCodeA A p (mulA A (ofNatA A 2) F'))
    have hmod : modA A (fileCodeA A (p :: post') (zeroA A)) (ofNatA A 2) = ofNatA A 1 := by
      rw [hF]; simpa using pa_mod_two_mul_add hPA true (onesCodeA A p (mulA A (ofNatA A 2) F'))
    rw [hdiv, hmod]
    set R_cur :=
      addA A (ofNatA A 1) (mulA A (ofNatA A 2) (seg.revCode A (mulA A (ofNatA A 4) R_tail)))
    have hscan_copy0 : ArithReach A M
        (cfgRC A copy1 (onesCodeA A p (mulA A (ofNatA A 2) F'))
          (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R_cur)))
        (cfgRC A copy0 F' (mulA A (ofNatA A 2) (onesCodeA A p (mulA A (ofNatA A 2) R_cur)))) := by
      rcases pa_cases hPA p with rfl | ⟨p', rfl⟩
      · rw [onesCodeA_zero hPA]
        have hs1 := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := false)
          (L' := F') (R := R_cur) hcopy1_1
        rw [onesCodeA_zero hPA]
        simpa [ofNat_zero_eq, pa_zero_add hPA] using arithReach_single hPA hs1
      · rw [onesCodeA_succ_left hPA]
        have hs1 := arithStepA_cfgRC_L hPA (b := true) (c := true) (w := false)
          (L' := onesCodeA A p' (mulA A (ofNatA A 2) F')) (R := R_cur) hcopy1_1
        have hsc := arith_scanLeft_ones hPA M copy0 hcopy0_1 p'
          (mulA A (ofNatA A 2) F') (mulA A (ofNatA A 2) R_cur)
        rw [← onesCodeA_succ_right hPA] at hsc
        have hs2 : ArithStepA A M
            (cfgRC A copy0 (mulA A (ofNatA A 2) F')
              (onesCodeA A (succA A p') (mulA A (ofNatA A 2) R_cur)))
            (cfgRC A copy0 F' (mulA A (ofNatA A 2) (onesCodeA A (succA A p')
              (mulA A (ofNatA A 2) R_cur)))) := by
          rw [onesCodeA_succ_left hPA]
          have hs2' := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
            (L' := F') (R := onesCodeA A p' (mulA A (ofNatA A 2) R_cur)) hcopy0_1
          simpa [ofNat_zero_eq, pa_zero_add hPA, onesCodeA_succ_left hPA] using hs2'
        have hs1' : ArithReach A M
            (cfgRC A copy1 (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A p'
              (mulA A (ofNatA A 2) F'))))
              (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R_cur)))
            (cfgRC A copy0 (onesCodeA A p' (mulA A (ofNatA A 2) F'))
              (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) R_cur)))) := by
          simpa [ofNat_zero_eq, pa_zero_add hPA] using arithReach_single hPA hs1
        exact arithReach_trans hPA hs1' (arithReach_trans hPA hsc (arithReach_single hPA hs2))
    have hcopy0_to_copy1 : ArithReach A M
        (cfgRC A copy0 F' (mulA A (ofNatA A 2) (onesCodeA A p (mulA A (ofNatA A 2) R_cur))))
        (cfgRC A copy1 (divA A F' (ofNatA A 2))
          (addA A (modA A F' (ofNatA A 2))
            (mulA A (ofNatA A 2)
              (addA A (ofNatA A 1)
                (mulA A (ofNatA A 2) ((SafeSegA.ones p (.zeroOne seg)).revCode A
                  (mulA A (ofNatA A 4) R_tail))))))) := by
      rcases pa_mod_two_cases hPA F' with ⟨bF', hbF'⟩
      have hF'eq :
        F' =
        addA A (ofNatA A (if bF' then 1 else 0)) (mulA A (ofNatA A 2) (divA A F' (ofNatA A 2))) :=
        by
        conv_lhs => rw [pa_divMod_two_eq hPA F', hbF']
      have hs3 := arithStepA_cfgRC_L hPA (b := bF') (c := false) (w := true)
        (L' := divA A F' (ofNatA A 2))
        (R := onesCodeA A p (mulA A (ofNatA A 2) R_cur)) hcopy0_0
      simp only [Bool.false_eq_true, ↓reduceIte, ofNat_zero_eq, pa_zero_add hPA] at hs3
      rw [← hF'eq] at hs3
      simpa only [hbF', SafeSegA.revCode, R_cur] using
        arithReach_single hPA hs3
    have hih := ih (SafeSegA.ones p (.zeroOne seg))
    have hseg_eq :
        (SafeSegA.ones p (.zeroOne seg)).fwdCode A (addA A (ofNatA A 1) (mulA A (ofNatA A 4) F')) =
          seg.fwdCode A
            (addA A (ofNatA A 1)
              (mulA A (ofNatA A 4)
                (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A p (mulA A
                  (ofNatA A 2) F')))))) := by
      simp only [SafeSegA.fwdCode]
      rw [← pa_two_mul_two hPA F', ← onesCodeA_succ_right hPA, pa_two_mul_two hPA,
        onesCodeA_succ_left hPA]
    rw [hseg_eq, ← hF] at hih
    exact arithReach_trans hPA hscan_copy0 (arithReach_trans hPA hcopy0_to_copy1 hih)

end ArithTreeDAG

section ListHelpers

abbrev regPrefixA := @regPrefix
abbrev regSuffixA := @regSuffix

theorem regPrefixA_length {A : Type} {R : ℕ} (regs : Fin R → A) (k : Fin R) :
    (regPrefixA regs k).length = k.val :=
  regPrefix_length regs k

theorem ofFn_splitA {A : Type} {R : ℕ} (regs : Fin R → A) (k : Fin R) :
    List.ofFn regs = regPrefixA regs k ++ [regs k] ++ regSuffixA regs k := by
  simpa only [List.append_assoc, List.singleton_append] using ofFn_split regs k

private theorem ofFn_updateRegA {A : Type} {R : ℕ} (regs : Fin R → A) (k : Fin R) (v : A) :
    List.ofFn (OpenTuring.Store.set regs k v) = regPrefixA regs k ++ [v] ++ regSuffixA regs k := by
  simpa only [List.append_assoc, List.singleton_append] using ofFn_updateReg regs k v

end ListHelpers

section ArithSim


variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in
/-- Canonical arithmetic encoding of a `LeftShiftArithHW` frame in `A ⊨ PA`. -/
noncomputable def frameCodeA (A : Type) [L_arith.Structure A] {N R P : ℕ}
    (hw : LeftShiftArithHW N R) (sitePath : Fin P → List Bool) (ρ : List Bool)
    (s : ArithRMState A R P) (n : A) : A :=
  winCfgA A hw.root (treeWinL hw.winWidth (sitePath s.pc)) (!((sitePath s.pc).headD false))
    (hw.homeGuard ++ ρ)
    (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn s.regs) (zeroA A))))
    (zeroA A)

theorem frameCodeA_ofNat {N R P : ℕ} (hw : LeftShiftArithHW N R)
    (sitePath : Fin P → List Bool) (base : ℤ) (ρ : List Bool)
    (s : State (Fin R) (Fin P)) (n : ℕ) :
    ofNatA A (zConfigToNat (hw.frameZConfig sitePath base ρ s.pc s.regs n)) =
      frameCodeA A hw sitePath ρ (ArithRMState.ofNat A s) (ofNatA A n) := by
  unfold frameZConfig frameCodeA winCfgA zConfigToNat ArithRMState.ofNat
  dsimp only
  simp only [stateToNat, ← pa_ofNat_cPair hPA]
  congr 2
  · rw [← ofNat_zero_eq (A := A), ← bits_nil,
      show (List.ofFn fun r => ofNatA A (s.regs r)) = (List.ofFn s.regs).map (ofNatA A) from
        (List.map_ofFn).symm,
      fileCodeA_ofNat hPA, pa_ofNat_mul hPA,
      show 4 * bits (registerBits (List.ofFn s.regs) []) =
        bits ([false, false] ++ registerBits (List.ofFn s.regs) []) from by
        rw [bits_append]; simp [bits_cons],
      onesCodeA_ofNat hPA, listCodeA_ofNat hPA, ← bits_append,
      listCodeA_ofNat hPA, ← bits_append]
    simp only [List.append_assoc]
  · congr 1
    rw [← ofNat_zero_eq (A := A), listCodeA_ofNat hPA, Nat.mul_zero, Nat.add_zero]

private theorem arith_frame_to_gate {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (sitePath : Fin P → List Bool) (ρ : List Bool) {pc : Fin P}
    {qG : Fin N} {cRest : Bool} {rsRest : List Bool}
    (hch1 : M.trans qG true = Transition.go true .left qG)
    (hrunG : twRun1 M atGate f hw.root
        (treeWinL hw.winWidth (sitePath pc)) (treeWinR hw.homeGuard (sitePath pc)) =
      some (qG, [], true :: cRest :: rsRest))
    (regs : Fin R → A) (n : A) :
    ArithReach A M
      (winCfgA A hw.root (treeWinL hw.winWidth (sitePath pc)) (!((sitePath pc).headD false))
        (hw.homeGuard ++
          ρ) (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn regs) (zeroA A))))
        (zeroA A))
      (cfgRC A qG (mulA A (ofNatA A 2) (fileCodeA A (List.ofFn regs) (zeroA A)))
        (mulA A (ofNatA A 2) (onesCodeA A (succA A n) (listCodeA A (cRest :: rsRest) (listCodeA A ρ
          (zeroA A)))))) := by
  set F := fileCodeA A (List.ofFn regs) (zeroA A)
  set Lbody := onesCodeA A n (mulA A (ofNatA A 4) F)
  set Rrho := listCodeA A ρ (zeroA A)
  set Rwin := listCodeA A (cRest :: rsRest) Rrho
  have htw := twRun1_arithSound hPA M Lbody Rrho atGate f hrunG
  have htw_eq :
    winCfgA A hw.root (treeWinL hw.winWidth (sitePath pc)) (!((sitePath pc).headD false))
      hw.homeGuard Lbody Rrho =
      winCfgA A hw.root (treeWinL hw.winWidth (sitePath pc)) (!((sitePath pc).headD false))
        (hw.homeGuard ++ ρ) Lbody (zeroA A) := by
    unfold winCfgA; rw [listCodeA_append hPA]
  have htw_rhs : winCfgA A qG [] true (cRest :: rsRest) Lbody Rrho =
      cfgRC A qG Lbody (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rwin)) := by
    rw [winCfgA_eq_cfgRC hPA, listCodeA_nil hPA, listCodeA_cons hPA]
    rfl
  rw [htw_eq, htw_rhs] at htw
  have hscan := arith_scanLeft_ones hPA M qG hch1 n (mulA A (ofNatA A 4) F) Rwin
  have h4F :
    mulA A (ofNatA A 4) F = addA A (ofNatA A 0) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) F)) := by
    rw [ofNat_zero_eq, pa_zero_add hPA, pa_two_mul_two hPA]
  have hs_last : ArithStepA A M
      (cfgRC A qG (mulA A (ofNatA A 4) F) (onesCodeA A n (addA A (ofNatA A 1)
        (mulA A (ofNatA A 2) Rwin))))
      (cfgRC A qG (mulA A (ofNatA A 2) F)
        (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin))) := by
    rw [← onesCodeA_succ_right hPA, onesCodeA_succ_left hPA, h4F]
    have hst := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
      (L' := mulA A (ofNatA A 2) F) (R := onesCodeA A n Rwin) hch1
    simpa [ofNat_zero_eq, pa_zero_add hPA, onesCodeA_succ_left hPA] using hst
  exact arithReach_trans hPA htw (arithReach_trans hPA hscan (arithReach_single hPA hs_last))

private theorem arith_winReturn_readSuccess {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (sitePath : Fin P → List Bool) (ρ : List Bool)
    (hreadS1 : M.trans hw.readSuccess true = Transition.go true .right hw.readSuccess)
    {cRest : Bool} {rsRest : List Bool} {tgt : Fin P}
    (hrunR : twRun M hw.atRoot f hw.readSuccess [true] (cRest :: rsRest) =
      some (hw.root, treeWinL hw.winWidth (sitePath tgt), treeWinR hw.homeGuard (sitePath tgt)))
    (regs' : Fin R → A) (n : A) :
    ArithReach A M
      (cfgRC A hw.readSuccess
        (addA A (ofNatA A 1) (mulA A (ofNatA A 8) (fileCodeA A (List.ofFn regs') (zeroA A))))
        (onesCodeA A (succA A n) (listCodeA A (cRest :: rsRest) (listCodeA A ρ (zeroA A)))))
      (winCfgA A hw.root (treeWinL hw.winWidth (sitePath tgt)) (!((sitePath tgt).headD false))
        (hw.homeGuard ++ ρ)
        (onesCodeA A (succA A n) (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn regs') (zeroA A))))
        (zeroA A)) := by
  set F' := fileCodeA A (List.ofFn regs') (zeroA A)
  set Rrho := listCodeA A ρ (zeroA A)
  set Rwin := listCodeA A (cRest :: rsRest) Rrho
  have hD := arith_scanRight_ones hPA M hw.readSuccess hreadS1 (succA A n)
    (addA A (ofNatA A 1) (mulA A (ofNatA A 8) F')) Rwin
  have hL_eq : onesCodeA A (succA A n) (addA A (ofNatA A 1) (mulA A (ofNatA A 8) F')) =
      listCodeA A [true] (onesCodeA A (succA A n) (mulA A (ofNatA A 4) F')) := by
    have h8 : mulA A (ofNatA A 8) F' = mulA A (ofNatA A 2) (mulA A (ofNatA A 4) F') := by
      rw [← pa_mul_assoc hPA, pa_ofNat_mul hPA]
    rw [h8, onesCodeA_succ_left hPA, ← onesCodeA_succ_right hPA, listCodeA_cons hPA,
      listCodeA_nil hPA]
    simp
  rw [hL_eq] at hD
  have hE := twRun_arithSound hPA M
    (onesCodeA A (succA A n) (mulA A (ofNatA A 4) F')) Rrho hw.atRoot f hrunR
  rw [winCfgA_eq_cfgRC hPA] at hE
  have hE_eq :
    winCfgA A hw.root (treeWinL hw.winWidth (sitePath tgt)) (!((sitePath tgt).headD false))
      hw.homeGuard (onesCodeA A (succA A n) (mulA A (ofNatA A 4) F')) Rrho =
      winCfgA A hw.root (treeWinL hw.winWidth (sitePath tgt)) (!((sitePath tgt).headD false))
        (hw.homeGuard ++ ρ) (onesCodeA A (succA A n) (mulA A (ofNatA A 4) F')) (zeroA A) := by
    unfold winCfgA; rw [listCodeA_append hPA]
  rw [hE_eq] at hE
  exact arithReach_trans hPA hD hE

private theorem arith_winReturn_readZero {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (sitePath : Fin P → List Bool) (ρ : List Bool)
    (hreadZ1 : M.trans hw.readZero true = Transition.go true .right hw.readZero)
    {cRest : Bool} {rsRest : List Bool} {tgt : Fin P}
    (hrunR : twRun M hw.atRoot f hw.readZero [true] (cRest :: rsRest) =
      some (hw.root, treeWinL hw.winWidth (sitePath tgt), treeWinR hw.homeGuard (sitePath tgt)))
    (regs' : Fin R → A) (n : A) :
    ArithReach A M
      (cfgRC A hw.readZero
        (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn regs') (zeroA A)))
        (onesCodeA A (succA A n) (listCodeA A (cRest :: rsRest) (listCodeA A ρ (zeroA A)))))
      (winCfgA A hw.root (treeWinL hw.winWidth (sitePath tgt)) (!((sitePath tgt).headD false))
        (hw.homeGuard ++ ρ)
        (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn regs') (zeroA A))))
        (zeroA A)) := by
  set F' := fileCodeA A (List.ofFn regs') (zeroA A)
  set Rrho := listCodeA A ρ (zeroA A)
  set Rwin := listCodeA A (cRest :: rsRest) Rrho
  have hD := arith_scanRight_ones hPA M hw.readZero hreadZ1 (succA A n)
    (mulA A (ofNatA A 4) F') Rwin
  have hL_eq : onesCodeA A (succA A n) (mulA A (ofNatA A 4) F') =
      listCodeA A [true] (onesCodeA A n (mulA A (ofNatA A 4) F')) := by
    rw [onesCodeA_succ_left hPA, listCodeA_cons hPA, listCodeA_nil hPA]
    rfl
  rw [hL_eq] at hD
  have hE := twRun_arithSound hPA M
    (onesCodeA A n (mulA A (ofNatA A 4) F')) Rrho hw.atRoot f hrunR
  rw [winCfgA_eq_cfgRC hPA] at hE
  have hE_eq :
    winCfgA A hw.root (treeWinL hw.winWidth (sitePath tgt)) (!((sitePath tgt).headD false))
      hw.homeGuard (onesCodeA A n (mulA A (ofNatA A 4) F')) Rrho =
      winCfgA A hw.root (treeWinL hw.winWidth (sitePath tgt)) (!((sitePath tgt).headD false))
        (hw.homeGuard ++ ρ) (onesCodeA A n (mulA A (ofNatA A 4) F')) (zeroA A) := by
    unfold winCfgA; rw [listCodeA_append hPA]
  rw [hE_eq] at hE
  exact arithReach_trans hPA hD hE

omit hPA in
private theorem twRun1_atRoot_q {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    {q qOut : Fin N} {wl wr wl' wr' : List Bool}
    (hrun : twRun1 M hw.atRoot f q wl wr = some (qOut, wl', wr')) :
    qOut = hw.root := by
  have stopped : hw.atRoot qOut wl' = true := OpenTuring.Machine.ListWindow.run1_stop (transition := transition M) hrun
  simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at stopped
  exact stopped.1

omit hPA in
private theorem twRun_atRoot_q {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    {q qOut : Fin N} {wl wr wl' wr' : List Bool}
    (hrun : twRun M hw.atRoot f q wl wr = some (qOut, wl', wr')) :
    qOut = hw.root := by
  have stopped : hw.atRoot qOut wl' = true := OpenTuring.Machine.ListWindow.run_stop (transition := transition M) hrun
  simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at stopped
  exact stopped.1

omit hPA in
private theorem twRun1_atGate_wl {N : ℕ} (M : TM N) (f : ℕ)
    {q qOut : Fin N} {wl wr wl' wr' : List Bool}
    (hrun : twRun1 M atGate f q wl wr = some (qOut, wl', wr')) :
    wl' = [] := by
  simpa [atGate] using (OpenTuring.Machine.ListWindow.run1_stop (transition := transition M) hrun)

private theorem arith_chain_entry {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (sitePath : Fin P → List Bool) (ρ : List Bool) (pc : Fin P)
    (chain : ℕ → Fin N) (chain0 : Fin N) (hch0 : chain 0 = chain0)
    (hstep0 : ∀ j,
      1 ≤ j → j ≤ R + 1 → M.trans (chain j) false = Transition.go false .left (chain (j - 1)))
    (hstep1 : ∀ j, 1 ≤ j → j ≤ R + 1 → M.trans (chain j) true = Transition.go true .left (chain j))
    (kReg : Fin R) {cRest : Bool} {rsRest : List Bool}
    (hrunG : twRun1 M atGate f hw.root
        (treeWinL hw.winWidth (sitePath pc)) (treeWinR hw.homeGuard (sitePath pc)) =
      some (chain (kReg.val + 2), [], true :: cRest :: rsRest))
    (regs : Fin R → A) (n : A) :
    ArithReach A M
      (winCfgA A hw.root (treeWinL hw.winWidth (sitePath pc)) (!((sitePath pc).headD false))
        (hw.homeGuard ++
          ρ) (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn regs) (zeroA A))))
        (zeroA A))
      (cfgRC A chain0
        (onesCodeA A (regs kReg) (mulA A (ofNatA A 2) (fileCodeA A (regSuffixA regs kReg)
          (zeroA A))))
        (addA A (ofNatA A 1) (mulA A (ofNatA A 2)
          (revFileCodeA A (regPrefixA regs kReg)
            (mulA A (ofNatA A 4) (onesCodeA A (succA A n) (listCodeA A (cRest :: rsRest)
              (listCodeA A ρ (zeroA A))))))))) := by
  let pre := regPrefixA regs kReg
  let post := regSuffixA regs kReg
  let v := regs kReg
  have hpre_len : pre.length = kReg.val := regPrefixA_length regs kReg
  have hsplit := ofFn_splitA regs kReg
  have hk_bound : kReg.val + 2 ≤ R + 1 := by omega
  have htop1 := hstep1 (kReg.val + 2) (by omega) hk_bound
  have htop0 := hstep0 (kReg.val + 2) (by omega) hk_bound
  have hA_B1 := arith_frame_to_gate hPA M hw f sitePath ρ htop1 hrunG regs n
  set Rwin := listCodeA A (cRest :: rsRest) (listCodeA A ρ (zeroA A))
  set Fpost := fileCodeA A post (zeroA A)
  set Ltail := onesCodeA A v (mulA A (ofNatA A 2) Fpost)
  have hfile_split : fileCodeA A (List.ofFn regs) (zeroA A) =
      fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Ltail)) := by
    rw [hsplit, fileCodeA_append, fileCodeA_append, fileCodeA, fileCodeA, onesCodeA_succ_left hPA]
  have hB2 : ArithStepA A M
      (cfgRC A (chain (kReg.val + 2)) (mulA A (ofNatA A 2) (fileCodeA A (List.ofFn regs) (zeroA A)))
        (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin)))
      (cfgRC A (chain (pre.length + 1))
        (fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Ltail)))
        (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin)))) := by
    rw [hfile_split]
    have hL0 :
      mulA A (ofNatA A 2) (fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Ltail))) =
        addA A (ofNatA A 0) (mulA A (ofNatA A 2)
          (fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Ltail)))) :=
      (by rw [ofNat_zero_eq, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
    have hR0 : mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin) =
        addA A (ofNatA A 0) (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin)) :=
      (by rw [ofNat_zero_eq, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
    rw [hL0, hR0]
    have hst := arithStepA_cfgRC_L hPA (b := false) (c := false) (w := false)
      (L' := fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Ltail)))
      (R := onesCodeA A (succA A n) Rwin) htop0
    have hsub : kReg.val + 2 - 1 = pre.length + 1 := by omega
    rw [hsub] at hst
    simpa [ofNat_zero_eq, pa_zero_add hPA] using hst
  have hB3 := arith_chainScan hPA M chain (R + 1) hstep0 hstep1 pre (by omega) true Ltail
    (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin))
  rw [pa_two_mul_two hPA] at hB2
  rw [hch0, pa_two_mul_two hPA] at hB3
  rw [show (if true = true then 1 else 0) = 1 from rfl] at hB3
  exact arithReach_trans hPA hA_B1 (arithReach_trans hPA (arithReach_single hPA hB2) hB3)

/-- **Halting soundness for `.halt` sites inside any `A ⊨ PA`**. -/
theorem arith_rmHalt_sound {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : Program (Fin R) (Fin P)) (sitePath : Fin P → List Bool) (live : Fin P → Bool)
    (ρ : List Bool)
    (hsites : ∀ pc : Fin P, hw.checkLiveSite M f prog sitePath live pc = true)
    {s : ArithRMState A R P} (hlive : live s.pc = true) (hhalt : prog s.pc = .halt) (n : A) :
    ArithHaltsFrom A M (frameCodeA A hw sitePath ρ s n) := by
  have hls := hsites s.pc
  simp only [checkLiveSite, hlive, ↓reduceIte, Bool.and_eq_true, checkTreeSite_eq, hhalt] at hls
  have hh := twRunHalt_arithSound hPA M
    (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn s.regs) (zeroA A))))
    (listCodeA A ρ (zeroA A)) f hls.2
  have hh_eq :
    winCfgA A hw.root (treeWinL hw.winWidth (sitePath s.pc)) (!((sitePath s.pc).headD false))
      hw.homeGuard (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn s.regs) (zeroA A))))
      (listCodeA A ρ (zeroA A)) = frameCodeA A hw sitePath ρ s n := by
    unfold frameCodeA winCfgA; rw [listCodeA_append hPA]
  rwa [hh_eq] at hh

/-- **Single-step simulation of `ArithRMStep` inside any `A ⊨ PA`** (uniform across `ℕ` and
nonstandard models `A`). -/
theorem arith_rmStep_sound {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : Program (Fin R) (Fin P)) (sitePath : Fin P → List Bool) (live : Fin P → Bool)
    (ρ : List Bool)
    (hhw : hw.checkArithHW M = true)
    (hsites : ∀ pc : Fin P, hw.checkLiveSite M f prog sitePath live pc = true)
    {s s' : ArithRMState A R P} (hlive : live s.pc = true)
    (hn_halt : prog s.pc ≠ .halt) (hstep : ArithRMStep A prog s s') (n : A) :
    ∃ n' : A, live s'.pc = true ∧
      ArithReach A M (frameCodeA A hw sitePath ρ s n) (frameCodeA A hw sitePath ρ s' n') := by
  have checkedRows := hw.checked M hhw
  have hchI0 := checkedRows.chainIBase
  have hchD0 := checkedRows.chainDBase
  have hchStep := checkedRows.chainRows
  have hcopy0_0 := checkedRows.copy0Off
  have hcopy0_1 := checkedRows.copy0On
  have hcopy1_0 := checkedRows.copy1Off
  have hcopy1_1 := checkedRows.copy1On
  have hdelB0 := checkedRows.delBeginOff
  have hdelB1 := checkedRows.delBeginOn
  have hdelT0 := checkedRows.delTestOff
  have hdelT1 := checkedRows.delTestOn
  have hgate0 := checkedRows.gateOff
  have hgate1 := checkedRows.gateOn
  have hretS0 := checkedRows.returnSuccessOff
  have hretS1 := checkedRows.returnSuccessOn
  have hretZ0 := checkedRows.returnZeroOff
  have hretZ1 := checkedRows.returnZeroOn
  have hreadS1 := checkedRows.readSuccessOn
  have hreadZ1 := checkedRows.readZeroOn
  have hls := hsites s.pc
  simp only [checkLiveSite, liveSuccsOk_eq, hlive, ↓reduceIte, Bool.and_eq_true] at hls
  rcases hls with ⟨hsucc, hsc⟩
  rw [checkTreeSite_eq] at hsc
  unfold ArithRMStep at hstep
  cases hprog : prog s.pc with
  | halt => exact absurd hprog hn_halt
  | jmp tgt =>
    simp only [hprog] at hstep hsc hsucc
    subst hstep
    rw [hw.runAddress_eq M hw.atRoot (twRun M hw.atRoot) rfl f (sitePath s.pc)] at hsc
    cases hrun : twRun1 M hw.atRoot f hw.root
        (treeWinL hw.winWidth (sitePath s.pc)) (treeWinR hw.homeGuard (sitePath s.pc)) with
    | none => simp [hrun] at hsc
    | some res =>
      rcases res with ⟨qOut, wl', wr'⟩
      have hqOut := twRun1_atRoot_q M hw f hrun
      simp only [hrun, frameIs, Bool.and_eq_true, beq_iff_eq] at hsc
      rcases hsc with ⟨hwl', hwr'⟩
      subst hqOut; subst hwl'; subst hwr'
      have htw := twRun1_arithSound hPA M
        (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn s.regs) (zeroA A))))
        (listCodeA A ρ (zeroA A)) hw.atRoot f hrun
      refine ⟨n, hsucc, ?_⟩
      simpa only [frameCodeA, winCfgA, listCodeA_append hPA] using htw
  | inc kReg nxt =>
    simp only [hprog] at hstep hsc hsucc
    subst hstep
    rw [hw.runAddress_eq M atGate (resumeGate M) (resumeGate_eq M) f (sitePath s.pc)] at hsc
    cases hrunG : twRun1 M atGate f hw.root
        (treeWinL hw.winWidth (sitePath s.pc)) (treeWinR hw.homeGuard (sitePath s.pc)) with
    | none => simp [hrunG] at hsc
    | some resG =>
      rcases resG with ⟨qG, wlG, wrG⟩
      simp only [hrunG, Bool.and_eq_true, decide_eq_true_eq] at hsc
      rcases hsc with ⟨hqG, hback⟩
      subst hqG
      have hwlG := twRun1_atGate_wl M f hrunG
      subst hwlG
      unfold backTo at hback
      cases wrG with
      | nil => simp at hback
      | cons bG rest =>
        cases bG with
        | false => simp at hback
        | true =>
          dsimp only at hback
          rw [hw.runReturn_eq M f hw.readSuccess [true] rest] at hback
          cases hrest_eq : rest with
          | nil =>
            cases f with
            | zero => simp [twRun_zero] at hback
            | succ f' =>
              rw [hrest_eq] at hback
              rw [twRun_succ] at hback
              by_cases hat : hw.atRoot hw.readSuccess [true] = true
              · simp [hat, frameIs, treeWinR] at hback
              · simp [hat, twStep_nil] at hback
          | cons cRest rsRest =>
            rw [hrest_eq] at hrunG hback
            cases hrunR : twRun M hw.atRoot f hw.readSuccess [true] (cRest :: rsRest) with
            | none => simp [hrunR] at hback
            | some resR =>
              rcases resR with ⟨qR, wlR, wrR⟩
              have hqR := twRun_atRoot_q M hw f hrunR
              simp only [hrunR, frameIs, Bool.and_eq_true, beq_iff_eq] at hback
              rcases hback with ⟨hwlR, hwrR⟩
              subst hqR; subst hwlR; subst hwrR
              let pre := regPrefixA s.regs kReg
              let post := regSuffixA s.regs kReg
              let v := s.regs kReg
              have hcentry := arith_chain_entry hPA M hw f sitePath ρ s.pc hw.chainI hw.copy0
                hchI0 (fun j h1 h2 => (hchStep j h1 h2).1) (fun j h1 h2 => (hchStep j h1 h2).2.1)
                kReg hrunG s.regs n
              set Rwin := listCodeA A (cRest :: rsRest) (listCodeA A ρ (zeroA A))
              set Fpost := fileCodeA A post (zeroA A)
              set Rpre := revFileCodeA A pre (mulA A (ofNatA A 4) (onesCodeA A (succA A n) Rwin))
              have hC1 : ArithReach A M
                  (cfgRC A hw.copy0 (onesCodeA A v (mulA A (ofNatA A 2) Fpost))
                    (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)))
                  (cfgRC A hw.copy1 (divA A Fpost (ofNatA A 2))
                    (addA A (modA A Fpost (ofNatA A 2))
                      (mulA A (ofNatA A 2)
                        (addA A (ofNatA A 1)
                          (mulA A (ofNatA A 2)
                            ((SafeSegA.ones (succA A v) (.revFile pre .nil)).revCode A
                              (mulA A (ofNatA A 4) (onesCodeA A (succA A n) Rwin)))))))) := by
                have hscan := arith_scanLeft_ones hPA M hw.copy0 hcopy0_1 v
                  (mulA A (ofNatA A 2) Fpost) Rpre
                have hs_extra : ArithStepA A M
                    (cfgRC A hw.copy0 (mulA A (ofNatA A 2) Fpost)
                      (onesCodeA A v (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre))))
                    (cfgRC A hw.copy0 Fpost
                      (mulA A (ofNatA A 2) (onesCodeA A (succA A v) Rpre))) := by
                  rw [← onesCodeA_succ_right hPA, onesCodeA_succ_left hPA]
                  have hF0 :
                    mulA A (ofNatA A 2) Fpost = addA A (ofNatA A 0) (mulA A (ofNatA A 2) Fpost) :=
                    (by rw [ofNat_zero_eq, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                  rw [hF0]
                  have hst := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
                    (L' := Fpost) (R := onesCodeA A v Rpre) hcopy0_1
                  simpa [ofNat_zero_eq, pa_zero_add hPA, onesCodeA_succ_left hPA] using hst
                rcases pa_mod_two_cases hPA Fpost with ⟨bF, hbF⟩
                have hFeq : Fpost = addA A (ofNatA A (if bF then 1 else 0))
                    (mulA A (ofNatA A 2) (divA A Fpost (ofNatA A 2))) := by
                  conv_lhs => rw [pa_divMod_two_eq hPA Fpost, hbF]
                have hs_sep : ArithStepA A M
                    (cfgRC A hw.copy0 Fpost (mulA A (ofNatA A 2) (onesCodeA A (succA A v) Rpre)))
                    (cfgRC A hw.copy1 (divA A Fpost (ofNatA A 2))
                      (addA A (modA A Fpost (ofNatA A 2))
                        (mulA A (ofNatA A 2)
                          (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A
                            (succA A v) Rpre)))))) := by
                  have hR0 : mulA A (ofNatA A 2) (onesCodeA A (succA A v) Rpre) =
                      addA A (ofNatA A 0) (mulA A (ofNatA A 2) (onesCodeA A (succA A v) Rpre)) :=
                    (by rw [ofNat_zero_eq, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                  have hst := arithStepA_cfgRC_L hPA (b := bF) (c := false) (w := true)
                    (L' := divA A Fpost (ofNatA A 2)) (R := onesCodeA A (succA A v) Rpre) hcopy0_0
                  simp only [Bool.false_eq_true, ↓reduceIte] at hst
                  rw [← hFeq, ← hR0] at hst
                  simpa [← hbF] using hst
                simpa only [SafeSegA.revCode, Rpre] using
                  arithReach_trans hPA hscan (arithReach_trans hPA (arithReach_single hPA hs_extra)
                    (arithReach_single hPA hs_sep))
              have hC2 := arith_copyShiftAndReturn hPA M hw.copy0 hw.copy1 hw.delTest hw.retS
                hw.gateArith hw.readSuccess hcopy0_0 hcopy0_1 hcopy1_0 hcopy1_1 hdelT1 hretS0
                hretS1 hgate0 hgate1 post (.ones (succA A v) (.revFile pre .nil))
                (onesCodeA A (succA A n) Rwin)
              have hfwd_eq :
                  (SafeSegA.ones (succA A v) (.revFile pre .nil)).fwdCode A
                      (addA A (ofNatA A 1) (mulA A (ofNatA A 4) Fpost)) =
                    fileCodeA A (List.ofFn (fun r => if r =
                      kReg then succA A v else s.regs r)) (zeroA A) := by
                have hupd := ofFn_updateRegA s.regs kReg (succA A v)
                change (SafeSegA.ones (succA A v) (.revFile pre .nil)).fwdCode A
                    (addA A (ofNatA A 1) (mulA A (ofNatA A 4) Fpost)) =
                  fileCodeA A (List.ofFn (OpenTuring.Store.set s.regs kReg (succA A v))) (zeroA A)
                rw [hupd, fileCodeA_append, fileCodeA_append, fileCodeA, fileCodeA]
                simp only [SafeSegA.fwdCode]
                rw [← pa_two_mul_two hPA Fpost, ← onesCodeA_succ_right hPA]
              rw [hfwd_eq] at hC2
              have hDE := arith_winReturn_readSuccess hPA M hw f sitePath ρ hreadS1 hrunR
                (fun r => if r = kReg then succA A v else s.regs r) n
              refine ⟨succA A n, hsucc, ?_⟩
              exact arithReach_trans hPA hcentry (arithReach_trans hPA hC1
                (arithReach_trans hPA hC2 hDE))
  | decNZ kReg zNxt nzNxt =>
    simp only [hprog] at hstep hsc hsucc
    simp only [Bool.and_eq_true] at hsucc
    rw [hw.runAddress_eq M atGate (resumeGate M) (resumeGate_eq M) f (sitePath s.pc)] at hsc
    cases hrunG : twRun1 M atGate f hw.root
        (treeWinL hw.winWidth (sitePath s.pc)) (treeWinR hw.homeGuard (sitePath s.pc)) with
    | none => simp [hrunG] at hsc
    | some resG =>
      rcases resG with ⟨qG, wlG, wrG⟩
      simp only [hrunG, Bool.and_eq_true, decide_eq_true_eq] at hsc
      rcases hsc with ⟨⟨hqG, hbackZ⟩, hbackNZ⟩
      subst hqG
      have hwlG := twRun1_atGate_wl M f hrunG
      subst hwlG
      unfold backTo at hbackZ hbackNZ
      cases wrG with
      | nil => simp at hbackZ
      | cons bG rest =>
        cases bG with
        | false => simp at hbackZ
        | true =>
          dsimp only at hbackZ hbackNZ
          rw [hw.runReturn_eq M f hw.readZero [true] rest] at hbackZ
          rw [hw.runReturn_eq M f hw.readSuccess [true] rest] at hbackNZ
          cases hrest_eq : rest with
          | nil =>
            cases f with
            | zero => simp [twRun_zero] at hbackZ
            | succ f' =>
              rw [hrest_eq] at hbackZ
              rw [twRun_succ] at hbackZ
              by_cases hat : hw.atRoot hw.readZero [true] = true
              · simp [hat, frameIs, treeWinR] at hbackZ
              · simp [hat, twStep_nil] at hbackZ
          | cons cRest rsRest =>
            rw [hrest_eq] at hrunG hbackZ hbackNZ
            let pre := regPrefixA s.regs kReg
            let post := regSuffixA s.regs kReg
            have hcentry := arith_chain_entry hPA M hw f sitePath ρ s.pc hw.chainD hw.delBegin
              hchD0 (fun j h1 h2 => (hchStep j h1 h2).2.2.1) (fun j h1 h2 =>
                (hchStep j h1 h2).2.2.2)
              kReg hrunG s.regs n
            set Rwin := listCodeA A (cRest :: rsRest) (listCodeA A ρ (zeroA A))
            set Fpost := fileCodeA A post (zeroA A)
            set Rpre := revFileCodeA A pre (mulA A (ofNatA A 4) (onesCodeA A (succA A n) Rwin))
            rcases hstep with ⟨hz, rfl⟩ | ⟨r', hsucc_r, rfl⟩
            · -- Zero branch (`regs kReg = 0`): jump to `zNxt`
              cases hrunZ : twRun M hw.atRoot f hw.readZero [true] (cRest :: rsRest) with
              | none => simp [hrunZ] at hbackZ
              | some resZ =>
                rcases resZ with ⟨qZ, wlZ, wrZ⟩
                have hqZ := twRun_atRoot_q M hw f hrunZ
                simp only [hrunZ, frameIs, Bool.and_eq_true, beq_iff_eq] at hbackZ
                rcases hbackZ with ⟨hwlZ, hwrZ⟩
                subst hqZ; subst hwlZ; subst hwrZ
                have hC1 : ArithReach A M
                    (cfgRC A hw.delBegin (onesCodeA A (s.regs kReg) (mulA A (ofNatA A 2) Fpost))
                      (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)))
                    (cfgRC A hw.retZ (mulA A (ofNatA A 2) Fpost)
                      (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre))) := by
                  rw [hz, onesCodeA_zero hPA]
                  have hF0 :
                    mulA A (ofNatA A 2) Fpost = addA A (ofNatA A 0) (mulA A (ofNatA A 2) Fpost) :=
                    (by rw [ofNat_zero_eq, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                  have hs1 : ArithStepA A M
                      (cfgRC A hw.delBegin (mulA A (ofNatA A 2) Fpost)
                        (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)))
                      (cfgRC A hw.delTest Fpost
                        (mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)))) :=
                          by
                    rw [hF0]
                    have hst := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
                      (L' := Fpost) (R := Rpre) hdelB1
                    simpa [ofNat_zero_eq, pa_zero_add hPA] using hst
                  have hs2 : ArithStepA A M
                      (cfgRC A hw.delTest Fpost
                        (mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre))))
                      (cfgRC A hw.retZ (mulA A (ofNatA A 2) Fpost)
                        (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre))) := by
                    have hR0 :
                      mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)) =
                        addA A (ofNatA A 0) (mulA A (ofNatA A 2) (addA A (ofNatA A 1)
                          (mulA A (ofNatA A 2) Rpre))) :=
                      (by rw [ofNat_zero_eq, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                    rw [hR0]
                    have hst := arithStepA_cfgRC_R hPA (b := false) (w := false)
                      (L := Fpost) (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)) hdelT0
                    simpa [ofNat_zero_eq, pa_zero_add hPA] using hst
                  exact arithReach_trans hPA (arithReach_single hPA hs1) (arithReach_single hPA hs2)
                have hC2 := arith_decZeroReturn hPA M hw.retZ hw.delBegin hw.delTest hw.readZero
                  hretZ0 hretZ1 hdelB0 hdelB1 hdelT0 pre (mulA A (ofNatA A 2) Fpost)
                  (onesCodeA A (succA A n) Rwin)
                have hfile_eq :
                  fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2)
                  (mulA A (ofNatA A 2) Fpost))) =
                    fileCodeA A (List.ofFn s.regs) (zeroA A) := by
                  rw [ofFn_splitA s.regs kReg, fileCodeA_append, fileCodeA_append, fileCodeA,
                    fileCodeA,
                    hz, onesCodeA_succ_left hPA, onesCodeA_zero hPA]
                rw [hfile_eq] at hC2
                have hDE := arith_winReturn_readZero hPA M hw f sitePath ρ hreadZ1 hrunZ s.regs n
                exact ⟨n, hsucc.1,
                  arithReach_trans hPA hcentry (arithReach_trans hPA hC1
                  (arithReach_trans hPA hC2 hDE))⟩
            · -- Nonzero branch (`regs kReg = succA r'`): decrement and jump to `nzNxt`
              cases hrunNZ : twRun M hw.atRoot f hw.readSuccess [true] (cRest :: rsRest) with
              | none => simp [hrunNZ] at hbackNZ
              | some resNZ =>
                rcases resNZ with ⟨qNZ, wlNZ, wrNZ⟩
                have hqNZ := twRun_atRoot_q M hw f hrunNZ
                simp only [hrunNZ, frameIs, Bool.and_eq_true, beq_iff_eq] at hbackNZ
                rcases hbackNZ with ⟨hwlNZ, hwrNZ⟩
                subst hqNZ; subst hwlNZ; subst hwrNZ
                set Lrem := onesCodeA A r' (mulA A (ofNatA A 2) Fpost)
                have hC1 : ArithReach A M
                    (cfgRC A hw.delBegin (onesCodeA A (s.regs kReg) (mulA A (ofNatA A 2) Fpost))
                      (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)))
                    (cfgRC A hw.retS (mulA A (ofNatA A 2) Lrem)
                      ((SafeSegA.ones (ofNatA A 1) (.revFile pre .nil)).revCode A
                        (mulA A (ofNatA A 4) (onesCodeA A (succA A n) Rwin)))) := by
                  rw [hsucc_r, onesCodeA_succ_left hPA]
                  have hs1 := arithStepA_cfgRC_L hPA (b := true) (c := true) (w := true)
                    (L' := Lrem) (R := Rpre) hdelB1
                  have hs2 := arithStepA_cfgRC_R hPA (b := true) (w := false)
                    (L := Lrem) (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)) hdelT1
                  have hs1' : ArithReach A M
                      (cfgRC A hw.delBegin (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Lrem))
                        (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)))
                      (cfgRC A hw.delTest Lrem
                        (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A
                          (ofNatA A 2) Rpre))))) :=
                    arithReach_single hPA hs1
                  have hs2' : ArithReach A M
                      (cfgRC A hw.delTest Lrem
                        (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A
                          (ofNatA A 2) Rpre)))))
                      (cfgRC A hw.retS (mulA A (ofNatA A 2) Lrem)
                        (onesCodeA A (ofNatA A 1) Rpre)) := by
                    simpa [ofNat_zero_eq, pa_zero_add hPA, ofNat_one_eq, onesCodeA_succ_left hPA,
                      onesCodeA_zero hPA] using
                      arithReach_single hPA hs2
                  simpa only [SafeSegA.revCode, Rpre] using arithReach_trans hPA hs1' hs2'
                have hbub :=
                  arith_bubbleZeroRight_safeSeg hPA M hw.retS hw.gateArith hw.copy1 hw.delTest
                  hretS0 hretS1 hgate1 hcopy1_0 hdelT1 (.ones (ofNatA A 1) (.revFile pre .nil))
                  Lrem (mulA A (ofNatA A 4) (onesCodeA A (succA A n) Rwin))
                set L_upd :=
                  fileCodeA A (List.ofFn (fun r => if r = kReg then r' else s.regs r)) (zeroA A)
                have hfwd_eq :
                    (SafeSegA.ones (ofNatA A 1) (.revFile pre .nil)).fwdCode A Lrem = L_upd := by
                  have hupd := ofFn_updateRegA s.regs kReg r'
                  change (SafeSegA.ones (ofNatA A 1) (.revFile pre .nil)).fwdCode A Lrem =
                    fileCodeA A (List.ofFn (OpenTuring.Store.set s.regs kReg r')) (zeroA A)
                  rw [hupd, fileCodeA_append, fileCodeA_append, fileCodeA, fileCodeA]
                  simp only [SafeSegA.fwdCode, ofNat_one_eq]
                  rw [onesCodeA_succ_left hPA, onesCodeA_zero hPA, ← onesCodeA_succ_left hPA]
                rw [hfwd_eq] at hbub
                have hC_exit : ArithReach A M
                    (cfgRC A hw.retS (mulA A (ofNatA A 2) L_upd) (mulA A (ofNatA A 4) (onesCodeA A
                      (succA A n) Rwin)))
                    (cfgRC A hw.readSuccess (addA A (ofNatA A 1) (mulA A (ofNatA A 8) L_upd))
                      (onesCodeA A (succA A n) Rwin)) := by
                  set RT := onesCodeA A (succA A n) Rwin
                  have h4R : mulA A (ofNatA A 4) RT =
                      addA A (ofNatA A 0) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) RT)) := by
                    rw [ofNat_zero_eq, pa_zero_add hPA, pa_two_mul_two hPA]
                  have hs3 : ArithStepA A M
                      (cfgRC A hw.retS (mulA A (ofNatA A 2) L_upd) (mulA A (ofNatA A 4) RT))
                      (cfgRC A hw.gateArith (mulA A (ofNatA A 4) L_upd) (mulA A (ofNatA A 2) RT)) :=
                        by
                    rw [h4R]
                    have hst := arithStepA_cfgRC_R hPA (b := false) (w := false)
                      (L := mulA A (ofNatA A 2) L_upd) (R := mulA A (ofNatA A 2) RT) hretS0
                    simpa [ofNat_zero_eq, pa_zero_add hPA, pa_two_mul_two hPA] using hst
                  have hs4 : ArithStepA A M
                      (cfgRC A hw.gateArith (mulA A (ofNatA A 4) L_upd) (mulA A (ofNatA A 2) RT))
                      (cfgRC A hw.readSuccess (addA A (ofNatA A 1) (mulA A (ofNatA A 8) L_upd))
                        RT) := by
                    have h2R :
                      mulA A (ofNatA A 2) RT = addA A (ofNatA A 0) (mulA A (ofNatA A 2) RT) :=
                      (by rw [ofNat_zero_eq, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                    have h8L : mulA A (ofNatA A 2) (mulA A (ofNatA A 4) L_upd) =
                      mulA A (ofNatA A 8) L_upd := by
                      rw [← pa_mul_assoc hPA, pa_ofNat_mul hPA]
                    rw [h2R]
                    have hst := arithStepA_cfgRC_R hPA (b := false) (w := true)
                      (L := mulA A (ofNatA A 4) L_upd) (R := RT) hgate0
                    simpa [h8L] using hst
                  exact arithReach_trans hPA (arithReach_single hPA hs3) (arithReach_single hPA hs4)
                have hDE := arith_winReturn_readSuccess hPA M hw f sitePath ρ hreadS1 hrunNZ
                  (fun r => if r = kReg then r' else s.regs r) n
                refine ⟨succA A n, hsucc.2, ?_⟩
                exact arithReach_trans hPA hcentry
                  (arithReach_trans hPA hC1 (arithReach_trans hPA hbub
                    (arithReach_trans hPA hC_exit hDE)))

theorem pa_definableFun1_fileCode_map {R : ℕ} (fs : List (Fin R))
    (g : Fin R → A → A) (hg : ∀ r : Fin R, DefinableFun1 A (g r)) :
    DefinableFun1 A (fun u => fileCodeA A (fs.map (fun r => g r u)) (zeroA A)) := by
  induction fs with
  | nil => simp only [List.map_nil, fileCodeA]; exact DefinableFun1.const (zeroA A)
  | cons r rs ih =>
    simp only [List.map_cons, fileCodeA]
    exact DefinableFun1.app2 (pa_definableFun2_onesCode hPA)
      (DefinableFun1.succ.comp (hg r))
      (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.const (ofNatA A 2)) ih)

/-- Full contextual DAG VM halting lift in `A ⊨ PA`:
if `prog` has a `β`-coded halting trajectory inside `A` starting from a live state `s₀`, then the
TM `M` reaches a halting configuration (`cFstA = 0`) from `frameCodeA A hw sitePath ρ s₀ n₀`. -/
theorem arith_haltsFrom_of_rmHalts {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : Program (Fin R) (Fin P)) (sitePath : Fin P → List Bool) (live : Fin P → Bool)
    (ρ : List Bool)
    (hhw : hw.checkArithHW M = true)
    (hsites : ∀ pc : Fin P, hw.checkLiveSite M f prog sitePath live pc = true)
    (s₀ : ArithRMState A R P) (hstart : live s₀.pc = true) (n₀ : A)
    (hrm : ArithRMHalts A prog s₀) :
    ArithHaltsFrom A M (frameCodeA A hw sitePath ρ s₀ n₀) := by
  rcases hrm with ⟨k, a, b, sₖ, ⟨h0, hsteps, hk⟩, hhalt⟩
  let FrameRel : A → A → Prop := fun u z =>
    ∃ (s : ArithRMState A R P) (n : A),
      live s.pc = true ∧ u = encodeRMStateA A s ∧ z = frameCodeA A hw sitePath ρ s n
  have hFrameRel_def : Definable2 A FrameRel := by
    let gReg : Fin R → A → A := fun r u => unpackFinA A R (cSndA A u) r
    have hgReg : ∀ r : Fin R, DefinableFun1 A (gReg r) := fun r =>
      DefinableFun1.comp (f := fun z => unpackFinA A R z r)
        (pa_definableFun1_unpackFinA hPA r) (pa_definableFun1_cSnd hPA)
    have hfile :
      DefinableFun1 A (fun u => fileCodeA A ((List.finRange R).map (fun r => gReg r u))
      (zeroA A)) :=
      pa_definableFun1_fileCode_map hPA (List.finRange R) gReg hgReg
    let winTerm : Fin P → A → A → A := fun pc u n =>
      winCfgA A hw.root (treeWinL hw.winWidth (sitePath pc)) (!((sitePath pc).headD false))
        (hw.homeGuard ++ ρ)
        (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A ((List.finRange R).map (fun r => gReg r u))
          (zeroA A))))
        (zeroA A)
    have hwinTerm : ∀ pc : Fin P, DefinableFun2 A (winTerm pc) := by
      intro pc
      dsimp only [winTerm]
      unfold winCfgA
      exact DefinableFun2.app2 (pa_definableFun2_cPair hPA)
        (DefinableFun2.const (ofNatA A (hw.root.val + 1)))
        (DefinableFun2.app2 (pa_definableFun2_cPair hPA)
          (DefinableFun2.app2 DefinableFun2.add
            (DefinableFun2.const (ofNatA A (bits (treeWinL hw.winWidth (sitePath pc)))))
            (DefinableFun2.app2 DefinableFun2.mul
              (DefinableFun2.const (pow2A A (ofNatA A (treeWinL hw.winWidth (sitePath pc)).length)))
              (DefinableFun2.app2 (pa_definableFun2_onesCode hPA)
                DefinableFun2.snd
                (DefinableFun2.app2 DefinableFun2.mul
                  (DefinableFun2.const (ofNatA A 4))
                  (DefinableFun2.comp_left hfile)))))
          (DefinableFun2.const (cPairA A (ofNatA A (if !((sitePath pc).headD false) then 1 else 0))
            (listCodeA A (hw.homeGuard ++ ρ) (zeroA A)))))
    let livePCs : List (Fin P) := (List.finRange P).filter live
    have hchar : ∀ u z : A, FrameRel u z ↔
        iterSndA A R (cSndA A u) = zeroA A ∧
        ∃ pc ∈ livePCs, cFstA A u = ofNatA A pc.val ∧ ∃ n : A, z = winTerm pc u n := by
      intro u z
      constructor
      · rintro ⟨s, n, hlive, rfl, rfl⟩
        have hs := (pa_exists_encodeRMState_iff hPA (encodeRMStateA A s)).mp ⟨s, rfl⟩
        refine ⟨hs.2, s.pc, by simp [livePCs, hlive],
          by simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA], n, ?_⟩
        simp only [winTerm, frameCodeA, winCfgA, listCodeA, List.ofFn_eq_map, gReg,
          encodeRMStateA, cSndA, pa_cUnpair_cPair hPA, pa_unpackFin_packFin hPA]
      · rintro ⟨hsnd, pc, hmem, hpc, n, rfl⟩
        have hlive : live pc = true := by
          simp only [livePCs, List.mem_filter, List.mem_finRange, true_and] at hmem; exact hmem
        have hpack : cSndA A u = packFinA A (unpackFinA A R (cSndA A u)) :=
          (pa_packFinA_unpackFinA_iff hPA _).mpr hsnd
        let s : ArithRMState A R P := ⟨pc, fun r => unpackFinA A R (cSndA A u) r⟩
        refine ⟨s, n, hlive, ?_, ?_⟩
        · unfold encodeRMStateA; rw [← hpc, ← hpack, pa_cPair_cUnpair hPA]
        · simp only [winTerm, frameCodeA, winCfgA, listCodeA, List.ofFn_eq_map, gReg, s]
    refine Definable2.equiv (fun u z => hchar u z) ?_
    have hsnd : Definable2 A (fun u _ => iterSndA A R (cSndA A u) = zeroA A) :=
      Definable2.of_left (Definable1.eq_const_right ((pa_definableFun1_iterSndA hPA R).comp
        (pa_definableFun1_cSnd hPA)))
    refine hsnd.and (definable2_exists_mem livePCs
      (R := fun pc u z => cFstA A u = ofNatA A pc.val ∧ ∃ n, z = winTerm pc u n) (fun pc _ => ?_))
    have hpc : Definable2 A (fun u _ => cFstA A u = ofNatA A pc.val) :=
      Definable2.of_left (Definable1.eq_const_right (pa_definableFun1_cFst hPA))
    refine hpc.and (Definable2.of_pair hPA (p := fun u z => ∃ n, z = winTerm pc u n) ?_)
    refine Definable1.ex ?_
    exact Definable2.eq_fun2
      (DefinableFun2.comp_left (pa_definableFun1_cSnd hPA))
      (DefinableFun2.app2 (g := winTerm pc) (hwinTerm pc)
        (DefinableFun2.comp_left (pa_definableFun1_cFst hPA))
        DefinableFun2.snd)
  have hHaltsFrom_def : Definable1 A (ArithHaltsFrom A M) :=
    Definable1.ex ((pa_definable2_arithReach hPA M).and
      (Definable2.of_right (Definable1.eq_const_right (pa_definableFun1_cFst hPA))))
  let P_sim : A → Prop := fun d =>
    ∀ w : A, addA A (cFstA A w) d = k → betaA A a b (cFstA A w) = cFstA A (cSndA A w) →
      FrameRel (cFstA A (cSndA A w)) (cSndA A (cSndA A w)) →
      ArithHaltsFrom A M (cSndA A (cSndA A w))
  have hP_def : Definable1 A P_sim := by
    refine Definable1.all ?_
    have fi := pa_definableFun1_cFst hPA
    have fu := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have fz := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have hbeta_eq : (fun w => betaA A a b (cFstA A w)) =
        fun w => modA A a (addA A (ofNatA A 1) (mulA A (succA A (cFstA A w)) b)) := by
      funext w; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
    have hbeta1 : DefinableFun1 A (fun w => betaA A a b (cFstA A w)) := by
      rw [hbeta_eq]
      exact DefinableFun1.app2 (pa_definableFun2_mod hPA) (DefinableFun1.const a)
        (DefinableFun1.app2 DefinableFun2.add (DefinableFun1.const (ofNatA A 1))
          (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.succ.comp fi)
            (DefinableFun1.const b)))
    have h1 : Definable2 A (fun d w => addA A (cFstA A w) d = k) :=
      Definable2.eq_fun2
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.comp_right fi) DefinableFun2.fst)
        (DefinableFun2.const k)
    have h2 : Definable2 A (fun _ w => betaA A a b (cFstA A w) = cFstA A (cSndA A w)) :=
      Definable2.of_right (Definable1.eq_funs hbeta1 fu)
    have h3 : Definable2 A (fun _ w => FrameRel (cFstA A (cSndA A w)) (cSndA A (cSndA A w))) :=
      Definable2.of_right (Definable1.comp2 hFrameRel_def fu fz)
    have h4 : Definable2 A (fun _ w => ArithHaltsFrom A M (cSndA A (cSndA A w))) :=
      Definable2.of_right (Definable1.comp_fun hHaltsFrom_def fz)
    exact h1.imp (h2.imp (h3.imp h4))
  have hall : ∀ d : A, P_sim d := by
    refine pa_induction hPA (P := P_sim) hP_def ?_ ?_
    · rintro w hi hbw ⟨s, n, hlive, hu_eq, hz_eq⟩
      have hik : cFstA A w = k := by simpa [(basicLaws_of_model hPA).add_zero] using hi
      rw [hik, hk] at hbw
      have hsk_eq := pa_encodeRMState_inj hPA (hbw.trans hu_eq).symm
      subst hsk_eq
      rw [hz_eq]
      exact arith_rmHalt_sound hPA M hw f prog sitePath live ρ hsites hlive hhalt n
    · rintro d ih w hid hbw ⟨s, n, hlive, hu_eq, hz_eq⟩
      by_cases hhp : prog s.pc = .halt
      · rw [hz_eq]; exact arith_rmHalt_sound hPA M hw f prog sitePath live ρ hsites hlive hhp n
      · have hilt : ltA A (cFstA A w) k := ⟨d, by simpa [(basicLaws_of_model hPA).add_succ] using hid⟩
        rcases hsteps (cFstA A w) hilt with ⟨s₁, s₂, h1, h2, hst12⟩
        have hs1_eq : s₁ = s := pa_encodeRMState_inj hPA (h1.symm.trans (hbw.trans hu_eq))
        subst hs1_eq
        rcases arith_rmStep_sound hPA M hw f prog sitePath live ρ hhw hsites hlive hhp hst12 n with
          ⟨n', hlive', hreach⟩
        let w' := cPairA A (succA A (cFstA A w))
          (cPairA A (encodeRMStateA A s₂) (frameCodeA A hw sitePath ρ s₂ n'))
        have hid' : addA A (cFstA A w') d = k := by
          simp only [w', cFstA, pa_cUnpair_cPair hPA, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]; exact hid
        have hbw' : betaA A a b (cFstA A w') = cFstA A (cSndA A w') := by
          simp only [w', cFstA, cSndA, pa_cUnpair_cPair hPA]; exact h2
        have hfr' : FrameRel (cFstA A (cSndA A w')) (cSndA A (cSndA A w')) := by
          simp only [w', cFstA, cSndA, pa_cUnpair_cPair hPA]
          exact ⟨s₂, n', hlive', rfl, rfl⟩
        have hhf' : ArithHaltsFrom A M (frameCodeA A hw sitePath ρ s₂ n') := by
          simpa [w', cSndA, pa_cUnpair_cPair hPA] using ih w' hid' hbw' hfr'
        rw [hz_eq]
        exact arithHaltsFrom_of_reach hPA hreach hhf'
  let w0 := cPairA A (zeroA A) (cPairA A (encodeRMStateA A s₀) (frameCodeA A hw sitePath ρ s₀ n₀))
  simpa [w0, cSndA, pa_cUnpair_cPair hPA] using
    hall k w0 (by simp [w0, cFstA, pa_cUnpair_cPair hPA, pa_zero_add hPA])
      (by simp [w0, cFstA, cSndA, pa_cUnpair_cPair hPA, h0])
      (by simp only [w0, cFstA, cSndA, pa_cUnpair_cPair hPA]; exact ⟨s₀, n₀, hstart, rfl, rfl⟩)

end ArithSim

end OpenTuring.RegisterMachine.UnaryDecoder
