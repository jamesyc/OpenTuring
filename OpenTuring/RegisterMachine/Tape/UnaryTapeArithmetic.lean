/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.Arithmetic.Model.BinaryHistory.Reach
public import OpenTuring.Machine.Binary.Terminal.Window
public import OpenTuring.RegisterMachine.Tape.UnaryFrame

/-! Model-valued tape codes, finite-window replay and unary scans.
These primitives use individual transition equations, not a decoder or controller. -/

@[expose] public section

namespace OpenTuring.RegisterMachine.UnaryDecoder

open OpenTuring.Encoding.Bits (bits bits_nil bits_cons bits_mod_two bits_div_two bits_append bits_replicate_true bits_lt_pow2)
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Machine.Binary.Terminal OpenTuring.RegisterMachine
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.Machine.Binary.Terminal.Window OpenTuring.RegisterMachine.UnaryFrame
open OpenTuring.Arithmetic.Model.BinaryHistory.ArithBoot

section TapeArithmetic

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
theorem pa_two_mul_two (x : A) :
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

/-- A left move can expose an arbitrary arithmetic left-tape code. -/
theorem LocalArithmetic.step_left {N : Nat} {M : TM N} {q next : Fin N} {read write : Bool}
    (row : M.trans q read = .go write .left next) (left right : A) :
    ArithStepA A M
      (cfgRC A q left (addA A (ofNatA A (if read then 1 else 0)) (mulA A (ofNatA A 2) right)))
      (cfgRC A next (divA A left (ofNatA A 2))
        (addA A (modA A left (ofNatA A 2))
          (mulA A (ofNatA A 2)
            (addA A (ofNatA A (if write then 1 else 0)) (mulA A (ofNatA A 2) right))))) := by
  have bounded := pa_mod_lt hPA left (ofNatA A 2) (pa_two_ne_zero hPA)
  obtain ⟨digit, bound, encoded⟩ := pa_lt_ofNat_cases hPA bounded
  have digitCases : digit = 0 ∨ digit = 1 := by omega
  obtain ⟨bit, bitValue⟩ : ∃ bit : Bool,
      modA A left (ofNatA A 2) = ofNatA A (if bit then 1 else 0) := by
    rcases digitCases with rfl | rfl
    · exact ⟨false, encoded⟩
    · exact ⟨true, encoded⟩
  have decomposition : left = addA A (ofNatA A (if bit then 1 else 0))
      (mulA A (ofNatA A 2) (divA A left (ofNatA A 2))) := by
    rw [← bitValue, pa_add_comm hPA]
    exact pa_div_add_mod hPA left (ofNatA A 2) (pa_two_ne_zero hPA)
  have edge := arithStepA_cfgRC_L hPA (b := bit) (c := read) (w := write)
    (L' := divA A left (ofNatA A 2)) (R := right) row
  rw [← decomposition] at edge
  simpa only [← bitValue] using edge

private theorem pa_two_mul_four (x : A) :
    mulA A (ofNatA A 2) (mulA A (ofNatA A 4) x) = mulA A (ofNatA A 8) x := by
  rw [← pa_mul_assoc hPA, pa_ofNat_mul hPA]

/-- The common two-cell success exit requires only the two off-rows. -/
theorem arith_finishSuccess {N : Nat} {M : TM N} {retS gate readSuccess : Fin N}
    (returnOff : M.trans retS false = .go false .right gate)
    (gateOff : M.trans gate false = .go true .right readSuccess) (file right : A) :
    ArithReach A M
      (cfgRC A retS (mulA A (ofNatA A 2) file) (mulA A (ofNatA A 4) right))
      (cfgRC A readSuccess (addA A (ofNatA A 1) (mulA A (ofNatA A 8) file)) right) := by
  have first := arithStepA_cfgRC_R hPA (b := false) (w := false)
    (L := mulA A (ofNatA A 2) file) (R := mulA A (ofNatA A 2) right) returnOff
  have second := arithStepA_cfgRC_R hPA (b := false) (w := true)
    (L := mulA A (ofNatA A 4) file) (R := right) gateOff
  simp only [Bool.false_eq_true, ↓reduceIte, pa_ofNat_zero, pa_zero_add hPA,
    pa_two_mul_two hPA] at first
  simp only [Bool.false_eq_true, ↓reduceIte, pa_ofNat_zero, pa_zero_add hPA,
    pa_two_mul_four hPA] at second
  exact arithReach_trans hPA (arithReach_single hPA first) (arithReach_single hPA second)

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
    have finish := arith_finishSuccess hPA hretS0 hgate0 (seg.fwdCode A (ofNatA A 1)) R_tail
    exact arithReach_trans hPA (arithReach_single hPA hs1)
      (arithReach_trans hPA (arithReach_single hPA hs2) (arithReach_trans hPA hbub finish))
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
      have edge := LocalArithmetic.step_left hPA hcopy0_0 F'
        (onesCodeA A p (mulA A (ofNatA A 2) R_cur))
      simpa only [Bool.false_eq_true, ↓reduceIte, ofNat_zero_eq, pa_zero_add hPA,
        SafeSegA.revCode, R_cur] using arithReach_single hPA edge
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

end TapeArithmetic

end OpenTuring.RegisterMachine.UnaryDecoder
