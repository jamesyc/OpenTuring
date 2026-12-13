/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.Arithmetic.Model.BinaryHistory
public import OpenTuring.Arithmetic.Model.PowerTwo
public import OpenTuring.Arithmetic.BetaTraces

/-! Arithmetic reachability and the lift of finite tape runs to models of Peano arithmetic. -/

@[expose] public section

namespace OpenTuring.Arithmetic.Model.BinaryHistory

open OpenTuring.Encoding.Bits (bits bits_nil bits_cons bits_mod_two bits_div_two bits_append bits_replicate_true bits_lt_pow2)
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Machine.Binary.Terminal
open OpenTuring.Arithmetic.Model

section ReachAlgebra

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in theorem ofNat_zero_eq : ofNatA A 0 = zeroA A := rfl
omit hPA in theorem ofNat_one_eq : ofNatA A 1 = succA A (zeroA A) := rfl
omit hPA in theorem ofNat_two_eq : ofNatA A 2 = succA A (succA A (zeroA A)) := rfl

theorem pa_two_ne_zero : ofNatA A 2 ≠ zeroA A :=
  (basicLaws_of_model hPA).succ_ne_zero _

theorem pa_one_mul (x : A) : mulA A (ofNatA A 1) x = x := by
  rw [ofNat_one_eq, pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA]

theorem pa_mul_one (x : A) : mulA A x (ofNatA A 1) = x := by
  rw [pa_mul_comm hPA, pa_one_mul hPA]

theorem pa_two_mul (x : A) : mulA A (ofNatA A 2) x = addA A x x := by
  rw [ofNat_two_eq, pa_succ_mul hPA, pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA]

theorem pa_pow2_add (x y : A) :
    pow2A A (addA A x y) = mulA A (pow2A A x) (pow2A A y) := by
  have hdef : Definable1 A (fun m => pow2A A (addA A x m) = mulA A (pow2A A x) (pow2A A m)) :=
    Definable1.eq_funs
      ((pa_definableFun1_pow2 hPA).comp (DefinableFun1.add_left x))
      (DefinableFun1.app2 DefinableFun2.mul
        (DefinableFun1.const (pow2A A x)) (pa_definableFun1_pow2 hPA))
  refine pa_induction hPA (P := fun m => pow2A A (addA A x m) = mulA A (pow2A A x) (pow2A A m)) hdef ?_ ?_ y
  · rw [(basicLaws_of_model hPA).add_zero, pa_pow2_zero hPA, pa_mul_one hPA]
  · intro m ihm
    calc pow2A A (addA A x (succA A m))
        = mulA A (ofNatA A 2) (mulA A (pow2A A x) (pow2A A m)) := by
          rw [(basicLaws_of_model hPA).add_succ, pa_pow2_succ hPA, ihm]
      _ = mulA A (mulA A (ofNatA A 2) (pow2A A x)) (pow2A A m) := by
          rw [← pa_mul_assoc hPA]
      _ = mulA A (mulA A (pow2A A x) (ofNatA A 2)) (pow2A A m) := by
          rw [pa_mul_comm hPA (ofNatA A 2) (pow2A A x)]
      _ = mulA A (pow2A A x) (pow2A A (succA A m)) := by
          rw [pa_mul_assoc hPA, pa_pow2_succ hPA]

theorem pa_pow2_ofNat (k : ℕ) : pow2A A (ofNatA A k) = ofNatA A (2 ^ k) := by
  induction k with
  | zero => simp [ofNat_zero_eq, pa_pow2_zero hPA]
  | succ k ih =>
    change pow2A A (succA A (ofNatA A k)) = ofNatA A (2 ^ (k + 1))
    rw [pa_pow2_succ hPA, ih, pa_ofNat_mul hPA, pow_succ']

theorem pa_sub_one_add {p : A} (hp : ltA A (zeroA A) p) :
    addA A (subA A p (ofNatA A 1)) (ofNatA A 1) = p := by
  rcases hp with ⟨w, hw⟩
  rw [pa_zero_add hPA] at hw
  have hw1 : addA A (ofNatA A 1) w = p := by
    rw [ofNat_one_eq, pa_succ_add hPA, pa_zero_add hPA, hw]
  rw [pa_sub_eq_of_add_eq hPA hw1, pa_add_comm hPA, hw1]

theorem pa_sub_one_add' {p : A} (hp : ltA A (zeroA A) p) :
    addA A (ofNatA A 1) (subA A p (ofNatA A 1)) = p := by
  rw [pa_add_comm hPA, pa_sub_one_add hPA hp]

theorem pa_ofNat_div (m n : ℕ) :
    divA A (ofNatA A m) (ofNatA A n) = ofNatA A (m / n) := by
  by_cases hn : n = 0
  · subst hn; simp [ofNat_zero_eq, pa_div_zero hPA]
  · have hne : ofNatA A n ≠ zeroA A := fun h =>
      hn (pa_ofNat_inj hPA (h.trans (ofNat_zero_eq (A := A)).symm))
    have hdm : ofNatA A m = addA A (mulA A (ofNatA A n) (ofNatA A (m / n))) (ofNatA A (m % n)) := by
      rw [pa_ofNat_mul hPA, pa_ofNat_add hPA, Nat.div_add_mod]
    have hlt : ltA A (ofNatA A (m % n)) (ofNatA A n) :=
      (pa_ofNat_lt_iff hPA).mpr (Nat.mod_lt m (Nat.pos_of_ne_zero hn))
    exact (pa_div_eq_of_eq_mul_add hPA hne hdm hlt).1

theorem pa_ofNat_mod (m n : ℕ) :
    modA A (ofNatA A m) (ofNatA A n) = ofNatA A (m % n) := by
  by_cases hn : n = 0
  · subst hn; simp [ofNat_zero_eq, pa_mod_zero hPA]
  · have hne : ofNatA A n ≠ zeroA A := fun h =>
      hn (pa_ofNat_inj hPA (h.trans (ofNat_zero_eq (A := A)).symm))
    have hdm : ofNatA A m = addA A (mulA A (ofNatA A n) (ofNatA A (m / n))) (ofNatA A (m % n)) := by
      rw [pa_ofNat_mul hPA, pa_ofNat_add hPA, Nat.div_add_mod]
    have hlt : ltA A (ofNatA A (m % n)) (ofNatA A n) :=
      (pa_ofNat_lt_iff hPA).mpr (Nat.mod_lt m (Nat.pos_of_ne_zero hn))
    exact (pa_div_eq_of_eq_mul_add hPA hne hdm hlt).2

theorem pa_div_two_mul_add (b : Bool) (x : A) :
    divA A (addA A (ofNatA A (if b then 1 else 0)) (mulA A (ofNatA A 2) x)) (ofNatA A 2) = x := by
  have heq : addA A (ofNatA A (if b then 1 else 0)) (mulA A (ofNatA A 2) x) =
      addA A (mulA A (ofNatA A 2) x) (ofNatA A (if b then 1 else 0)) :=
    pa_add_comm hPA _ _
  have hlt : ltA A (ofNatA A (if b then 1 else 0)) (ofNatA A 2) :=
    (pa_ofNat_lt_iff hPA).mpr (by cases b <;> decide)
  exact (pa_div_eq_of_eq_mul_add hPA (pa_two_ne_zero hPA) heq hlt).1

theorem pa_mod_two_mul_add (b : Bool) (x : A) :
    modA A (addA A (ofNatA A (if b then 1 else 0)) (mulA A (ofNatA A 2) x)) (ofNatA A 2) =
      ofNatA A (if b then 1 else 0) := by
  have heq : addA A (ofNatA A (if b then 1 else 0)) (mulA A (ofNatA A 2) x) =
      addA A (mulA A (ofNatA A 2) x) (ofNatA A (if b then 1 else 0)) :=
    pa_add_comm hPA _ _
  have hlt : ltA A (ofNatA A (if b then 1 else 0)) (ofNatA A 2) :=
    (pa_ofNat_lt_iff hPA).mpr (by cases b <;> decide)
  exact (pa_div_eq_of_eq_mul_add hPA (pa_two_ne_zero hPA) heq hlt).2

theorem pa_ofNat_tri (n : ℕ) : triA A (ofNatA A n) = ofNatA A (triA ℕ n) := by
  have h2t : mulA A (ofNatA A 2) (triA A (ofNatA A n)) =
      mulA A (ofNatA A 2) (ofNatA A (triA ℕ n)) := by
    rw [pa_mul_two_tri hPA, ← pa_ofNat_succ, pa_ofNat_mul hPA, pa_ofNat_mul hPA]
    have hnat : 2 * triA ℕ n = n * (n + 1) := by
      have h := pa_mul_two_tri nat_models_PA n
      simpa [mulA_nat, succA_nat, ofNatA_nat] using h
    rw [← hnat]
  have hd1 := pa_div_mul_cancel_left hPA (q := triA A (ofNatA A n)) (pa_two_ne_zero hPA)
  have hd2 := pa_div_mul_cancel_left hPA (q := ofNatA A (triA ℕ n)) (pa_two_ne_zero hPA)
  rw [← hd1, h2t, hd2]

theorem pa_ofNat_cPair (x y : ℕ) :
    cPairA A (ofNatA A x) (ofNatA A y) = ofNatA A (cPairA ℕ x y) := by
  unfold cPairA
  rw [pa_ofNat_add hPA, pa_ofNat_tri hPA, pa_ofNat_add hPA]
  simp [addA_nat]

theorem pa_ofNat_cFst (z : ℕ) :
    cFstA A (ofNatA A z) = ofNatA A (cFstA ℕ z) := by
  have hnat : z = cPairA ℕ (cFstA ℕ z) (cSndA ℕ z) := (pa_cPair_cUnpair nat_models_PA z).symm
  conv_lhs => rw [hnat, ← pa_ofNat_cPair hPA]
  simp only [cFstA, pa_cUnpair_cPair hPA]

theorem pa_ofNat_cSnd (z : ℕ) :
    cSndA A (ofNatA A z) = ofNatA A (cSndA ℕ z) := by
  have hnat : z = cPairA ℕ (cFstA ℕ z) (cSndA ℕ z) := (pa_cPair_cUnpair nat_models_PA z).symm
  conv_lhs => rw [hnat, ← pa_ofNat_cPair hPA]
  simp only [cSndA, pa_cUnpair_cPair hPA]

omit hPA in
/-- Existential `β`-coded finite-history reachability in `A` from `z₀` to `z₁`. -/
def ArithReach {N : ℕ} (A : Type) [L_arith.Structure A] (M : TM N) (z₀ z₁ : A) : Prop :=
  ∃ k a b : A, ArithReachesA A M k a b z₀ z₁

/-- First-order `L_arith`-definability of `ArithReach A M`. -/
theorem pa_definable2_arithReach {N : ℕ} (M : TM N) :
    Definable2 A (ArithReach A M) := by
  -- Variables 0, 1 = z₀, z₁; quantified 2 = k, 3 = a, 4 = b
  let z₀ : L_arith.Term (Empty ⊕ Fin 5) := bvarA 0
  let z₁ : L_arith.Term (Empty ⊕ Fin 5) := bvarA 1
  let k : L_arith.Term (Empty ⊕ Fin 5) := bvarA 2
  let a : L_arith.Term (Empty ⊕ Fin 5) := bvarA 3
  let b : L_arith.Term (Empty ⊕ Fin 5) := bvarA 4
  let fInit : L_arith.BoundedFormula Empty 5 := fBeta a b tZero z₀
  let fEnd : L_arith.BoundedFormula Empty 5 := fBeta a b k z₁
  let fSteps : L_arith.BoundedFormula Empty 5 :=
    BoundedFormula.all
      (let i : L_arith.Term (Empty ⊕ Fin 6) := bvarA 5
       fLt i (liftT (Nat.le_succ 5) k) ⟹
         BoundedFormula.ex (BoundedFormula.ex
           (let u1 : L_arith.Term (Empty ⊕ Fin 8) := bvarA 6
            let u2 : L_arith.Term (Empty ⊕ Fin 8) := bvarA 7
            fBeta (liftT (by omega) a) (liftT (by omega) b) (liftT (by omega) i) u1 ⊓
            fBeta (liftT (by omega) a) (liftT (by omega) b) (tSucc (liftT (by omega) i)) u2 ⊓
            fStep M u1 u2)))
  refine ⟨0, Fin.elim0,
    BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex (fInit ⊓ fSteps ⊓ fEnd))),
    fun args => ?_⟩
  let x := args 0
  let y := args 1
  have valuation : Fin.append (Fin.elim0 : Fin 0 → A) args =
      Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → A) x) y := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i
  rw [valuation]
  change ArithReach A M x y ↔ _
  dsimp only [fInit, fEnd, fSteps]
  simp only [ArithReach, ArithReachesA, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_fLt,
    realize_fBeta hPA, realize_fStep hPA]
  constructor
  · rintro ⟨kv, av, bv, h0, hs, he⟩
    refine ⟨kv, av, bv, ⟨?_, ?_⟩, ?_⟩
    · simpa [z₀, a, b, bvarA, Term.realize_var, realize_tZero, Sum.elim_inr, Fin.snoc] using h0
    · intro i hi
      refine ⟨betaA A av bv i, betaA A av bv (succA A i), ⟨?_, ?_⟩, ?_⟩
      · simp [a, b, bvarA, liftT, Term.realize_var, Fin.snoc]
      · simp [a, b, bvarA, liftT, Term.realize_var, realize_tSucc, Fin.snoc]
      · simpa [bvarA, liftT, Term.realize_relabel, Term.realize_var, Fin.snoc] using
          hs i
            (by simpa [k, bvarA, liftT, Term.realize_relabel, Term.realize_var, Fin.snoc] using hi)
    · simpa [z₁, k, a, b, bvarA, Term.realize_var, Sum.elim_inr, Fin.snoc] using he
  · rintro ⟨kv, av, bv, ⟨h0, hs⟩, he⟩
    refine ⟨kv, av, bv, ?_, ?_, ?_⟩
    · simpa [z₀, a, b, bvarA, Term.realize_var, realize_tZero, Sum.elim_inr, Fin.snoc] using h0
    · intro i hi
      rcases hs i
        (by simpa [k, bvarA, liftT, Term.realize_relabel, Term.realize_var, Fin.snoc] using hi) with
        ⟨u1, u2, ⟨hb1, hb2⟩, hst⟩
      have hb1' : betaA A av bv i = u1 := by
        simpa [a, b, bvarA, liftT, Term.realize_relabel, Term.realize_var, Fin.snoc] using hb1
      have hb2' : betaA A av bv (succA A i) = u2 := by
        simpa [a, b, bvarA, liftT, Term.realize_relabel, Term.realize_var, realize_tSucc,
          Fin.snoc] using hb2
      rw [hb1', hb2']
      simpa [bvarA, liftT, Term.realize_var, Fin.snoc] using hst
    · simpa [z₁, k, a, b, bvarA, Term.realize_var, Sum.elim_inr, Fin.snoc] using he

theorem arithReach_refl {N : ℕ} (M : TM N) (z : A) : ArithReach A M z z := by
  obtain ⟨a, b, trace⟩ := OpenTuring.Arithmetic.BetaTraces.refl (R := ArithStepA A M) hPA z
  exact ⟨zeroA A, a, b, trace⟩

theorem arithReach_single {N : ℕ} {M : TM N} {z₀ z₁ : A}
    (hs : ArithStepA A M z₀ z₁) : ArithReach A M z₀ z₁ := by
  obtain ⟨a, b, trace⟩ := OpenTuring.Arithmetic.BetaTraces.single hPA hs
  exact ⟨ofNatA A 1, a, b, trace⟩

theorem arithReach_trans {N : ℕ} {M : TM N} {z₀ z₁ z₂ : A}
    (h1 : ArithReach A M z₀ z₁) (h2 : ArithReach A M z₁ z₂) : ArithReach A M z₀ z₂ := by
  obtain ⟨m, a₁, b₁, first⟩ := h1
  obtain ⟨n, a₂, b₂, last⟩ := h2
  obtain ⟨a, b, trace⟩ := OpenTuring.Arithmetic.BetaTraces.trans (R := ArithStepA A M) hPA first last
  exact ⟨addA A m n, a, b, trace⟩

theorem arithReach_step {N : ℕ} {M : TM N} {z₀ z₁ z₂ : A}
    (h1 : ArithReach A M z₀ z₁) (hs : ArithStepA A M z₁ z₂) : ArithReach A M z₀ z₂ :=
  arithReach_trans hPA h1 (arithReach_single hPA hs)

omit hPA in
/-- Internal halting from configuration `z₀` in `A`: reaches some `zₖ` with state code `0`. -/
def ArithHaltsFrom {N : ℕ} (A : Type) [L_arith.Structure A] (M : TM N) (z₀ : A) : Prop :=
  ∃ zₖ : A, ArithReach A M z₀ zₖ ∧ cFstA A zₖ = zeroA A

theorem arithHaltsFrom_of_reach {N : ℕ} {M : TM N} {z₀ z₁ : A}
    (hr : ArithReach A M z₀ z₁) (hh : ArithHaltsFrom A M z₁) :
    ArithHaltsFrom A M z₀ := by
  rcases hh with ⟨zₖ, h1, hq⟩
  exact ⟨zₖ, arithReach_trans hPA hr h1, hq⟩

theorem arithHaltsFrom_of_halted {N : ℕ} {M : TM N} {z : A}
    (hq : cFstA A z = zeroA A) : ArithHaltsFrom A M z :=
  ⟨z, arithReach_refl hPA M z, hq⟩

end ReachAlgebra

section BitHelpers

theorem bits_trimFalse (xs : List Bool) : bits (trimFalse xs) = bits xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    unfold trimFalse
    split
    · next h =>
      have hbs : bits bs = 0 := by rw [← ih, h]; rfl
      cases b <;> simp [bits_cons, hbs]
    · next rest h =>
      simp [bits_cons, ← ih]

end BitHelpers

namespace ArithBoot

theorem zConfigToNat_trim {N : ℕ} (zc : ZConfig N) :
    zConfigToNat zc.trim = zConfigToNat zc := by
  dsimp only [zConfigToNat, ZConfig.trim, Zipper.trim]
  rw [bits_trimFalse, bits_trimFalse]

theorem zConfigToNat_of_toConfig_eq {N : ℕ} {z₁ z₂ : ZConfig N}
    (h : z₁.toConfig = z₂.toConfig) : zConfigToNat z₁ = zConfigToNat z₂ := by
  rw [← zConfigToNat_trim z₁, ← zConfigToNat_trim z₂, (ZConfig.toConfig_eq_iff z₁ z₂).mp h]

section BootInModel

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem arithStepA_ofNat {N : ℕ} (M : TM N) {n₁ n₂ : ℕ}
    (hs : ArithStepA ℕ M n₁ n₂) :
    ArithStepA A M (ofNatA A n₁) (ofNatA A n₂) := by
  unfold ArithStepA at hs ⊢
  simp only [pa_ofNat_cFst hPA, pa_ofNat_cSnd hPA]
  rcases hs with ⟨hq0, hn⟩ | ⟨qi, b, hqi, hb, htr⟩
  · left
    refine ⟨?_, by rw [hn]⟩
    simpa [zeroA_nat, ofNat_zero_eq] using congrArg (ofNatA A) hq0
  · right
    refine ⟨qi, b, ?_, ?_, ?_⟩
    · simpa [ofNatA_nat] using congrArg (ofNatA A) hqi
    · simpa [ofNatA_nat] using congrArg (ofNatA A) hb
    · cases hd : (M.trans qi b).dir <;>
        · simp only [hd] at htr ⊢
          rw [htr]
          simp only [← pa_ofNat_cPair hPA, ← pa_ofNat_div hPA, ← pa_ofNat_mod hPA,
            ← pa_ofNat_mul hPA, ← pa_ofNat_add hPA, ← pa_ofNat_cFst hPA, ← pa_ofNat_cSnd hPA,
            divA_nat, modA_nat, mulA_nat, addA_nat, ofNatA_nat]

theorem zstep_arithStepA {N : ℕ} (M : TM N) (zc : ZConfig N) :
    ArithStepA A M (ofNatA A (zConfigToNat zc)) (ofNatA A (zConfigToNat (M.zstep zc))) :=
  arithStepA_ofNat hPA M (arithStepA_nat_zstep M zc)

/-- A native run embeds with exactly its standard number of transitions. -/
theorem zsteps_trace {N : ℕ} (M : TM N) (k : ℕ) (zc : ZConfig N) :
    ∃ a b, ArithReachesA A M (ofNatA A k) a b (ofNatA A (zConfigToNat zc))
      (ofNatA A (zConfigToNat (M.zsteps k zc))) := by
  induction k with
  | zero => exact BetaTraces.refl hPA _
  | succ k ih =>
    obtain ⟨_, _, prior⟩ := ih
    obtain ⟨_, _, last⟩ := BetaTraces.single hPA (zstep_arithStepA hPA M (M.zsteps k zc))
    rw [TM.zsteps_succ', ← pa_ofNat_add hPA k 1]
    exact BetaTraces.trans hPA prior last

theorem zsteps_arithReachA {N : ℕ} (M : TM N) (k : ℕ) (zc : ZConfig N) :
    ArithReach A M (ofNatA A (zConfigToNat zc)) (ofNatA A (zConfigToNat (M.zsteps k zc))) :=
  ⟨_, zsteps_trace hPA M k zc⟩

theorem reaches_arithReachA {N : ℕ} {M : TM N} {z₁ z₂ : ZConfig N}
    (h : M.Reaches z₁.toConfig z₂.toConfig) :
    ArithReach A M (ofNatA A (zConfigToNat z₁)) (ofNatA A (zConfigToNat z₂)) := by
  rcases h with ⟨k, hk⟩
  rw [← TM.zsteps_toConfig] at hk
  rw [← zConfigToNat_of_toConfig_eq hk]
  exact zsteps_arithReachA hPA M k z₁

end BootInModel

end ArithBoot

end OpenTuring.Arithmetic.Model.BinaryHistory
