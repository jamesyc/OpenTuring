/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OpenTuring.Machine.Binary.Terminal
public import OpenTuring.Arithmetic.Model.PA.Standard
public import OpenTuring.Arithmetic.BetaTraces
public import OpenTuring.Arithmetic.Model.BinaryHistory.Syntax
public import OpenTuring.Encoding.Bits

/-! Packed arithmetic histories for binary machines with explicit terminal rows.
States and the two tape halves are coded by Cantor pairs. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.Encoding.Bits (bits bits_nil bits_cons bits_mod_two bits_div_two bits_append bits_replicate_true bits_lt_pow2)
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Machine.Binary.Terminal
open OpenTuring.FirstOrder.ParameterVector

section TMArith

/-- Encode a `ZConfig N` into a single `ℕ` via nested Cantor pairing `(q, (L, (c, R)))`. -/
noncomputable def zConfigToNat {N : ℕ} (zc : ZConfig N) : ℕ :=
  cPairA ℕ (stateToNat zc.state)
    (cPairA ℕ (bits zc.tape.left)
      (cPairA ℕ (if zc.tape.cur then 1 else 0) (bits zc.tape.right)))

/-- Initial configuration code `cPair 1 (cPair 0 (cPair 0 0))` in any `L_arith`-structure. -/
noncomputable def initZConfigA (A : Type) [L_arith.Structure A] : A :=
  cPairA A (ofNatA A 1) (cPairA A (zeroA A) (cPairA A (zeroA A) (zeroA A)))

/-- Single-step relation on packed TM configuration codes `(q, (L, (c, R)))` inside `A`. -/
def ArithStepA {N : ℕ} (A : Type) [L_arith.Structure A] (M : TM N) (z z' : A) : Prop :=
  let q := cFstA A z
  let rest := cSndA A z
  let L := cFstA A rest
  let cr := cSndA A rest
  let c := cFstA A cr
  let R := cSndA A cr
  (q = zeroA A ∧ z' = z) ∨
  (∃ (qi : Fin N) (b : Bool),
    q = ofNatA A (qi.val + 1) ∧
    c = ofNatA A (if b then 1 else 0) ∧
    let tr := M.trans qi b
    let q' := ofNatA A (stateToNat tr.next)
    let w := ofNatA A (if tr.write then 1 else 0)
    match tr.dir with
    | .left =>
      z' = cPairA A q'
        (cPairA A (divA A L (ofNatA A 2))
          (cPairA A (modA A L (ofNatA A 2)) (addA A w (mulA A (ofNatA A 2) R))))
    | .right =>
      z' = cPairA A q'
        (cPairA A (addA A w (mulA A (ofNatA A 2) L))
          (cPairA A (modA A R (ofNatA A 2)) (divA A R (ofNatA A 2)))))

/-- `k`-step reachability from `z₀` to `zₖ` via a Gödel `β`-sequence in `A`. -/
def ArithReachesA {N : ℕ} (A : Type) [L_arith.Structure A] (M : TM N)
    (k a b z₀ zₖ : A) : Prop :=
  BetaTraces.Trace (ArithStepA A M) k a b z₀ zₖ

/-- Witness `(k, a, b)` for a `Σ₁` halting history of `M` in `A`. -/
def IsHaltingHistoryA {N : ℕ} (A : Type) [L_arith.Structure A] (M : TM N)
    (k a b : A) : Prop :=
  ∃ zₖ : A, ArithReachesA A M k a b (initZConfigA A) zₖ ∧ cFstA A zₖ = zeroA A

section TMArithSound

theorem zConfigToNat_init {N : ℕ} [NeZero N] :
    zConfigToNat (ZConfig.init (N := N)) = initZConfigA ℕ := by
  simp [zConfigToNat, ZConfig.init, Zipper.blank, stateToNat, initZConfigA, ofNatA_nat, zeroA_nat]

theorem arithStepA_nat_zstep {N : ℕ} (M : TM N) (zc : ZConfig N) :
    ArithStepA ℕ M (zConfigToNat zc) (zConfigToNat (M.zstep zc)) := by
  unfold ArithStepA zConfigToNat
  have hfst := pa_cUnpair_cPair nat_models_PA
  simp only [cFstA, cSndA]
  have hf1 : ∀ x y : ℕ, (cUnpairA ℕ (cPairA ℕ x y)).1 = x := fun x y => by rw [hfst]
  have hs1 : ∀ x y : ℕ, (cUnpairA ℕ (cPairA ℕ x y)).2 = y := fun x y => by rw [hfst]
  rw [hf1, hs1, hf1, hs1, hf1, hs1]
  cases hst : zc.state with
  | none =>
    left
    refine ⟨rfl, ?_⟩
    simp [TM.zstep, hst, stateToNat]
  | some q =>
    right
    refine ⟨q, zc.tape.cur, by simp [stateToNat, ofNatA_nat], (ofNatA_nat _).symm, ?_⟩
    simp only [TM.zstep, hst, Zipper.step, Zipper.write, Zipper.move]
    cases hd : (M.trans q zc.tape.cur).dir with
    | left =>
      simp only [Zipper.moveLeft, stateToNat, ofNatA_nat, divA_nat, modA_nat, addA_nat, mulA_nat,
        bits_div_two, bits_mod_two, bits_cons]
      rfl
    | right =>
      simp only [Zipper.moveRight, stateToNat, ofNatA_nat, divA_nat, modA_nat, addA_nat, mulA_nat,
        bits_div_two, bits_mod_two, bits_cons]
      rfl

theorem arithStepA_nat_unique {N : ℕ} (M : TM N) (zc : ZConfig N) {z' : ℕ}
    (h : ArithStepA ℕ M (zConfigToNat zc) z') : z' = zConfigToNat (M.zstep zc) := by
  have h1 := h
  unfold ArithStepA zConfigToNat at h1
  have hfst := pa_cUnpair_cPair nat_models_PA
  have hf1 : ∀ x y : ℕ, (cUnpairA ℕ (cPairA ℕ x y)).1 = x := fun x y => by rw [hfst]
  have hs1 : ∀ x y : ℕ, (cUnpairA ℕ (cPairA ℕ x y)).2 = y := fun x y => by rw [hfst]
  simp only [cFstA, cSndA] at h1
  rw [hf1, hs1, hf1, hs1, hf1, hs1] at h1
  rcases h1 with ⟨hq0, hz'⟩ | ⟨qi, b, hqi, hb, hstep⟩
  · have hnone : zc.state = none := by
      cases hst : zc.state with
      | none => rfl
      | some q => simp [hst, stateToNat, zeroA_nat] at hq0
    rw [hz', TM.zstep, hnone]; dsimp only [zConfigToNat]; rw [hnone]
  · cases hst : zc.state with
    | none => simp [hst, stateToNat, ofNatA_nat] at hqi
    | some q =>
      have hq_eq : q = qi := by
        simp only [hst, stateToNat, ofNatA_nat, Nat.add_right_cancel_iff] at hqi
        exact Fin.ext hqi
      have hb_eq : zc.tape.cur = b := by
        cases hcur : zc.tape.cur <;> cases b <;> simp [hcur, ofNatA_nat] at hb ⊢
      subst hq_eq; subst hb_eq
      simp only [TM.zstep, hst, Zipper.step, Zipper.write, Zipper.move, zConfigToNat]
      cases hd : (M.trans q zc.tape.cur).dir with
      | left =>
        rw [hd] at hstep; rw [hstep]
        simp [Zipper.moveLeft, stateToNat, ofNatA_nat, divA_nat, modA_nat, addA_nat, mulA_nat,
          bits_div_two, bits_mod_two, bits_cons]
      | right =>
        rw [hd] at hstep; rw [hstep]
        simp [Zipper.moveRight, stateToNat, ofNatA_nat, divA_nat, modA_nat, addA_nat, mulA_nat,
          bits_div_two, bits_mod_two, bits_cons]

theorem nat_halts_iff_exists_history {N : ℕ} [NeZero N] (M : TM N) :
    M.Halts ↔ ∃ k a b : ℕ, IsHaltingHistoryA ℕ M k a b := by
  rw [TM.halts_iff_zsteps]
  constructor
  · rintro ⟨k, hk⟩
    have hseq : ∀ m : ℕ, ∃ a b : ℕ,
        ∀ i : ℕ, i ≤ m → betaA ℕ a b i = zConfigToNat (M.zsteps i ZConfig.init) := by
      intro m
      induction m with
      | zero =>
        rcases pa_beta_extend nat_models_PA 0 0 0 (zConfigToNat (M.zsteps 0 ZConfig.init)) with ⟨a,
          b, _, h0⟩
        refine ⟨a, b, fun i hi => ?_⟩
        have : i = 0 := Nat.le_zero.mp hi
        subst this; exact h0
      | succ m ih =>
        rcases ih with ⟨a, b, hab⟩
        rcases pa_beta_extend nat_models_PA a b (m + 1)
            (zConfigToNat (M.zsteps (m + 1) ZConfig.init)) with ⟨a', b', hagree, hs⟩
        refine ⟨a', b', fun i hi => ?_⟩
        rcases Nat.eq_or_lt_of_le hi with rfl | hilt
        · exact hs
        · have hle : i ≤ m := Nat.lt_succ_iff.mp hilt
          rw [hagree i ((ltA_nat i (m + 1)).mpr hilt), hab i hle]
    rcases hseq k with ⟨a, b, hab⟩
    refine ⟨k, a, b, zConfigToNat (M.zsteps k ZConfig.init), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [zeroA_nat, hab 0 (Nat.zero_le k), ← zConfigToNat_init (N := N)]; rfl
    · intro i hi
      have hilt : i < k := (ltA_nat i k).mp hi
      rw [succA_nat, hab i (Nat.le_of_lt hilt), hab (i + 1) hilt, TM.zsteps_succ']
      exact arithStepA_nat_zstep M (M.zsteps i ZConfig.init)
    · exact hab k (Nat.le_refl k)
    · have hnone : (M.zsteps k ZConfig.init).state = none := hk
      simp only [zConfigToNat, cFstA, hnone, stateToNat, zeroA_nat]
      exact (Prod.ext_iff.mp (pa_cUnpair_cPair nat_models_PA 0 _)).1
  · rintro ⟨k, a, b, zₖ, ⟨h0, hsteps, hk⟩, hhalted⟩
    have hmatch : ∀ i : ℕ, i ≤ k → betaA ℕ a b i = zConfigToNat (M.zsteps i ZConfig.init) := by
      intro i hi
      induction i with
      | zero =>
        rw [← zeroA_nat, h0, ← zConfigToNat_init (N := N)]; rfl
      | succ i ih =>
        have hilt : i < k := hi
        have hstep := hsteps i ((ltA_nat i k).mpr hilt)
        rw [ih (Nat.le_of_lt hilt)] at hstep
        have heq := arithStepA_nat_unique M (M.zsteps i ZConfig.init) hstep
        simpa [succA_nat, TM.zsteps_succ'] using heq
    have hzk : zₖ = zConfigToNat (M.zsteps k ZConfig.init) :=
      hk.symm.trans (hmatch k (Nat.le_refl k))
    rw [hzk] at hhalted
    simp only [zConfigToNat, cFstA, zeroA_nat] at hhalted
    rw [(Prod.ext_iff.mp (pa_cUnpair_cPair nat_models_PA _ _)).1] at hhalted
    refine ⟨k, ?_⟩
    cases hst : (M.zsteps k ZConfig.init).state with
    | none => exact hst
    | some q => simp [hst, stateToNat] at hhalted

end TMArithSound

section Sigma1SentenceSyntax

theorem realize_liftT_succ {A : Type} [L_arith.Structure A] {n : ℕ}
    (t : L_arith.Term (Empty ⊕ Fin n)) (v : Empty → A) (xs : Fin n → A) (a : A) :
    Term.realize (Sum.elim v (Fin.snoc xs a)) (liftT (Nat.le_succ n) t) =
      Term.realize (Sum.elim v xs) t := by
  simp only [liftT, Term.realize_relabel]
  congr 1
  funext s
  rcases s with e | i
  · exact Empty.elim e
  · exact snoc_lt xs a i.val i.isLt

theorem realize_liftT_add {A : Type} [L_arith.Structure A] {n k : ℕ}
    (t : L_arith.Term (Empty ⊕ Fin n)) (v : Empty → A) (xs : Fin n → A)
    (ys : Fin (n + k) → A) (hys : ∀ i : Fin n, ys ⟨i.val, by omega⟩ = xs i) :
    Term.realize (Sum.elim v ys) (liftT (Nat.le_add_right n k) t) =
      Term.realize (Sum.elim v xs) t := by
  simp only [liftT, Term.realize_relabel]
  congr 1
  funext s
  rcases s with e | i
  · exact Empty.elim e
  · exact hys i

theorem realize_fLt {A : Type} [L_arith.Structure A] {n : ℕ}
    (t₁ t₂ : L_arith.Term (Empty ⊕ Fin n)) (v : Empty → A) (xs : Fin n → A) :
    BoundedFormula.Realize (fLt t₁ t₂) v xs ↔
      ltA A (Term.realize (Sum.elim v xs) t₁) (Term.realize (Sum.elim v xs) t₂) := by
  simp only [fLt, eqFA, bvarA, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    realize_tAdd, realize_tSucc, realize_liftT_succ, Term.realize_var, Sum.elim_inr,
    snoc_eq _ _ _ rfl]
  rfl

theorem realize_fCPair {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {n : ℕ}
    (x y z : L_arith.Term (Empty ⊕ Fin n)) (v : Empty → A) (xs : Fin n → A) :
    BoundedFormula.Realize (fCPair x y z) v xs ↔
      cPairA A (Term.realize (Sum.elim v xs) x) (Term.realize (Sum.elim v xs) y) =
        Term.realize (Sum.elim v xs) z := by
  simp only [fCPair, eqFA, bvarA, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_tAdd, realize_tMul, realize_tSucc, realize_numTerm,
    Term.realize_var, Sum.elim_inr]
  have hsnoc : ∀ (s tr : A) (t : L_arith.Term (Empty ⊕ Fin n)),
      Term.realize (Sum.elim v (Fin.snoc (Fin.snoc xs s) tr)) (liftT (Nat.le_add_right n 2) t) =
        Term.realize (Sum.elim v xs) t := fun s tr t =>
    realize_liftT_add (k := 2) t v xs (Fin.snoc (Fin.snoc xs s) tr)
      (fun i => by
        have hi := i.isLt
        rw [snoc_lt (n := n + 1) _ _ i.val (by omega), snoc_lt (n := n) _ _ i.val hi])
  have hs0 : ∀ s tr : A, (Fin.snoc (Fin.snoc xs s) tr : Fin (n + 2) → A) ⟨n, by omega⟩ = s :=
    fun s tr => by rw [snoc_lt (n := n + 1) _ _ n (by omega), snoc_eq (n := n) _ _ n rfl]
  have hs1 : ∀ s tr : A, (Fin.snoc (Fin.snoc xs s) tr : Fin (n + 2) → A) ⟨n + 1, by omega⟩ = tr :=
    fun s tr => by rw [snoc_eq (n := n + 1) _ _ (n + 1) rfl]
  simp only [hsnoc, hs0, hs1]
  constructor
  · rintro ⟨s, tr, ⟨hs, htr⟩, hz⟩
    have h2ne : ofNatA A 2 ≠ zeroA A := (basicLaws_of_model hPA).succ_ne_zero _
    have htr_eq : tr = triA A s := by
      have hd := congrArg (fun w => divA A w (ofNatA A 2)) htr
      rw [pa_div_mul_cancel_left hPA h2ne] at hd
      exact hd
    rw [hz, htr_eq, hs]; rfl
  · intro hc
    let vx := Term.realize (Sum.elim v xs) x
    let vy := Term.realize (Sum.elim v xs) y
    refine ⟨addA A vx vy, triA A (addA A vx vy), ⟨rfl, pa_mul_two_tri hPA _⟩, hc.symm⟩

theorem realize_fBeta {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {n : ℕ}
    (a b i y : L_arith.Term (Empty ⊕ Fin n)) (v : Empty → A) (xs : Fin n → A) :
    BoundedFormula.Realize (fBeta a b i y) v xs ↔
      betaA A (Term.realize (Sum.elim v xs) a) (Term.realize (Sum.elim v xs) b)
        (Term.realize (Sum.elim v xs) i) = Term.realize (Sum.elim v xs) y := by
  simp only [fBeta, eqFA, bvarA, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_tAdd, realize_tMul, realize_tSucc,
    Term.realize_var, Sum.elim_inr]
  have hsnoc : ∀ (q d : A) (t : L_arith.Term (Empty ⊕ Fin n)),
      Term.realize (Sum.elim v (Fin.snoc (Fin.snoc xs q) d)) (liftT (Nat.le_add_right n 2) t) =
        Term.realize (Sum.elim v xs) t := fun q d t =>
    realize_liftT_add (k := 2) t v xs (Fin.snoc (Fin.snoc xs q) d)
      (fun j => by
        have hj := j.isLt
        rw [snoc_lt (n := n + 1) _ _ j.val (by omega), snoc_lt (n := n) _ _ j.val hj])
  have hs0 : ∀ q d : A, (Fin.snoc (Fin.snoc xs q) d : Fin (n + 2) → A) ⟨n, by omega⟩ = q :=
    fun q d => by rw [snoc_lt (n := n + 1) _ _ n (by omega), snoc_eq (n := n) _ _ n rfl]
  have hs1 : ∀ q d : A, (Fin.snoc (Fin.snoc xs q) d : Fin (n + 2) → A) ⟨n + 1, by omega⟩ = d :=
    fun q d => by rw [snoc_eq (n := n + 1) _ _ (n + 1) rfl]
  simp only [hsnoc, hs0, hs1]
  let va := Term.realize (Sum.elim v xs) a
  let vb := Term.realize (Sum.elim v xs) b
  let vi := Term.realize (Sum.elim v xs) i
  let vy := Term.realize (Sum.elim v xs) y
  let m := succA A (mulA A (succA A vi) vb)
  have hm : m ≠ zeroA A := (basicLaws_of_model hPA).succ_ne_zero _
  constructor
  · rintro ⟨q, d, haq, hd⟩
    exact (pa_div_eq_of_eq_mul_add hPA hm haq ⟨d, hd⟩).2
  · intro hbeta
    refine ⟨divA A va m, ?_⟩
    have hlt : ltA A (modA A va m) m := pa_mod_lt hPA va m hm
    rw [show modA A va m = betaA A va vb vi from rfl, hbeta] at hlt
    rcases hlt with ⟨d, hd⟩
    exact ⟨d, by rw [← hbeta]; exact pa_div_add_mod hPA va m hm, hd⟩

theorem realize_fDisj {A : Type} [L_arith.Structure A] {n : ℕ}
    (l : List (L_arith.BoundedFormula Empty n)) (v : Empty → A) (xs : Fin n → A) :
    BoundedFormula.Realize (fDisj l) v xs ↔ ∃ φ ∈ l, BoundedFormula.Realize φ v xs := by
  induction l with
  | nil => simp [fDisj]
  | cons φ φs ih => simp [fDisj, ih]

theorem realize_fUnpack {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {n : ℕ}
    (z q L c R : L_arith.Term (Empty ⊕ Fin n)) (v : Empty → A) (xs : Fin n → A) :
    BoundedFormula.Realize (fUnpack z q L c R) v xs ↔
      let vz := Term.realize (Sum.elim v xs) z
      let vq := Term.realize (Sum.elim v xs) q
      let vL := Term.realize (Sum.elim v xs) L
      let vc := Term.realize (Sum.elim v xs) c
      let vR := Term.realize (Sum.elim v xs) R
      cFstA A vz = vq ∧
      cFstA A (cSndA A vz) = vL ∧
      cFstA A (cSndA A (cSndA A vz)) = vc ∧
      cSndA A (cSndA A (cSndA A vz)) = vR := by
  simp only [fUnpack, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fCPair hPA]
  have hsnoc : ∀ (rest cr : A) (t : L_arith.Term (Empty ⊕ Fin n)),
      Term.realize (Sum.elim v (Fin.snoc (Fin.snoc xs rest) cr)) (liftT (Nat.le_add_right n 2) t) =
        Term.realize (Sum.elim v xs) t := fun rest cr t =>
    realize_liftT_add (k := 2) t v xs (Fin.snoc (Fin.snoc xs rest) cr)
      (fun j => by
        have hj := j.isLt
        rw [snoc_lt (n := n + 1) _ _ j.val (by omega), snoc_lt (n := n) _ _ j.val hj])
  have hs0 : ∀ rest cr : A, (Fin.snoc (Fin.snoc xs rest) cr : Fin (n + 2) →
    A) ⟨n, by omega⟩ = rest :=
    fun rest cr => by rw [snoc_lt (n := n + 1) _ _ n (by omega), snoc_eq (n := n) _ _ n rfl]
  have hs1 : ∀ rest cr : A, (Fin.snoc (Fin.snoc xs rest) cr : Fin (n + 2) →
    A) ⟨n + 1, by omega⟩ = cr :=
    fun rest cr => by rw [snoc_eq (n := n + 1) _ _ (n + 1) rfl]
  let vz := Term.realize (Sum.elim v xs) z
  let vq := Term.realize (Sum.elim v xs) q
  let vL := Term.realize (Sum.elim v xs) L
  let vc := Term.realize (Sum.elim v xs) c
  let vR := Term.realize (Sum.elim v xs) R
  constructor
  · rintro ⟨rest, cr, ⟨h1, h2⟩, h3⟩
    simp only [hsnoc, bvarA, Term.realize_var, Sum.elim_inr, hs0, hs1] at h1 h2 h3
    have hup1 := congrArg (cUnpairA A) h1
    rw [pa_cUnpair_cPair hPA] at hup1
    have hfq : cFstA A vz = vq := (Prod.ext_iff.mp hup1).1.symm
    have hsr : cSndA A vz = rest := (Prod.ext_iff.mp hup1).2.symm
    have hup2 := congrArg (cUnpairA A) h2
    rw [pa_cUnpair_cPair hPA, ← hsr] at hup2
    have hfL : cFstA A (cSndA A vz) = vL := (Prod.ext_iff.mp hup2).1.symm
    have hscr : cSndA A (cSndA A vz) = cr := (Prod.ext_iff.mp hup2).2.symm
    have hup3 := congrArg (cUnpairA A) h3
    rw [pa_cUnpair_cPair hPA, ← hscr] at hup3
    exact ⟨hfq, hfL, (Prod.ext_iff.mp hup3).1.symm, (Prod.ext_iff.mp hup3).2.symm⟩
  · rintro ⟨hq, hL, hc, hR⟩
    refine ⟨cSndA A vz, cSndA A (cSndA A vz), ⟨?_, ?_⟩, ?_⟩
    · simp only [hsnoc, bvarA, Term.realize_var, Sum.elim_inr, hs0]
      rw [← hq]; exact pa_cPair_cUnpair hPA vz
    · simp only [hsnoc, bvarA, Term.realize_var, Sum.elim_inr, hs0, hs1]
      rw [← hL]; exact pa_cPair_cUnpair hPA (cSndA A vz)
    · simp only [hsnoc, bvarA, Term.realize_var, Sum.elim_inr, hs1]
      rw [← hc, ← hR]; exact pa_cPair_cUnpair hPA (cSndA A (cSndA A vz))

private theorem pa_divMod_two_iff {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) (x q r : A) :
    (q = divA A x (ofNatA A 2) ∧ r = modA A x (ofNatA A 2)) ↔
      (x = addA A (mulA A (ofNatA A 2) q) r ∧ (r = zeroA A ∨ r = ofNatA A 1)) := by
  have h2ne : ofNatA A 2 ≠ zeroA A := (basicLaws_of_model hPA).succ_ne_zero _
  have hr_lt2 : (r = zeroA A ∨ r = ofNatA A 1) ↔ ltA A r (ofNatA A 2) := by
    constructor
    · rintro (rfl | rfl)
      · exact ⟨ofNatA A 1, by rw [pa_zero_add hPA]; rfl⟩
      · exact ⟨zeroA A, by rw [pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]; rfl⟩
    · intro hlt
      rcases pa_lt_ofNat_cases hPA hlt with ⟨k, hk, rfl⟩
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · left; rfl
      · right; rfl
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨pa_div_add_mod hPA x (ofNatA A 2) h2ne, hr_lt2.mpr (pa_mod_lt hPA x (ofNatA A 2) h2ne)⟩
  · rintro ⟨heq, hr⟩
    have hs := pa_div_eq_of_eq_mul_add hPA h2ne heq (hr_lt2.mp hr)
    exact ⟨hs.1.symm, hs.2.symm⟩

theorem realize_fStep {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {N : ℕ}
    (M : TM N) {n : ℕ} (z z' : L_arith.Term (Empty ⊕ Fin n)) (v : Empty → A) (xs : Fin n → A) :
    BoundedFormula.Realize (fStep M z z') v xs ↔
      ArithStepA A M (Term.realize (Sum.elim v xs) z) (Term.realize (Sum.elim v xs) z') := by
  simp only [fStep, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, realize_fUnpack hPA, realize_fDisj,
    BoundedFormula.realize_bdEqual]
  let vz := Term.realize (Sum.elim v xs) z
  let vz' := Term.realize (Sum.elim v xs) z'
  have hsnoc : ∀ (q L c R q' L' c' R' : A) (t : L_arith.Term (Empty ⊕ Fin n)),
      Term.realize (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs q) L) c) R) q') L') c') R'))
        (liftT (Nat.le_add_right n 8) t) = Term.realize (Sum.elim v xs) t :=
    fun q L c R q' L' c' R' t =>
      realize_liftT_add (k := 8) t v xs
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc xs q) L) c) R) q') L') c') R')
        (fun j => by
          have hj := j.isLt
          rw [snoc_lt (n := n + 7) _ _ j.val (by omega), snoc_lt (n := n + 6) _ _ j.val (by omega),
            snoc_lt (n := n + 5) _ _ j.val (by omega), snoc_lt (n := n + 4) _ _ j.val (by omega),
            snoc_lt (n := n + 3) _ _ j.val (by omega), snoc_lt (n := n + 2) _ _ j.val (by omega),
            snoc_lt (n := n + 1) _ _ j.val (by omega), snoc_lt (n := n) _ _ j.val hj])
  have hv0 : ∀ (q L c R q' L' c' R' : A),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs q) L) c) R)
        q') L') c') R' :
        Fin (n + 8) → A) ⟨n, by omega⟩ = q := fun _ _ _ _ _ _ _ _ => by
    rw [snoc_lt (n := n + 7) _ _ n (by omega), snoc_lt (n := n + 6) _ _ n (by omega),
      snoc_lt (n := n + 5) _ _ n (by omega), snoc_lt (n := n + 4) _ _ n (by omega),
      snoc_lt (n := n + 3) _ _ n (by omega), snoc_lt (n := n + 2) _ _ n (by omega),
      snoc_lt (n := n + 1) _ _ n (by omega), snoc_eq (n := n) _ _ n rfl]
  have hv1 : ∀ (q L c R q' L' c' R' : A),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs q) L) c) R)
        q') L') c') R' :
        Fin (n + 8) → A) ⟨n + 1, by omega⟩ = L := fun _ _ _ _ _ _ _ _ => by
    rw [snoc_lt (n := n + 7) _ _ (n + 1) (by omega), snoc_lt (n := n + 6) _ _ (n + 1) (by omega),
      snoc_lt (n := n + 5) _ _ (n + 1) (by omega), snoc_lt (n := n + 4) _ _ (n + 1) (by omega),
      snoc_lt (n := n + 3) _ _ (n + 1) (by omega), snoc_lt (n := n + 2) _ _ (n + 1) (by omega),
      snoc_eq (n := n + 1) _ _ (n + 1) rfl]
  have hv2 : ∀ (q L c R q' L' c' R' : A),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs q) L) c) R)
        q') L') c') R' :
        Fin (n + 8) → A) ⟨n + 2, by omega⟩ = c := fun _ _ _ _ _ _ _ _ => by
    rw [snoc_lt (n := n + 7) _ _ (n + 2) (by omega), snoc_lt (n := n + 6) _ _ (n + 2) (by omega),
      snoc_lt (n := n + 5) _ _ (n + 2) (by omega), snoc_lt (n := n + 4) _ _ (n + 2) (by omega),
      snoc_lt (n := n + 3) _ _ (n + 2) (by omega), snoc_eq (n := n + 2) _ _ (n + 2) rfl]
  have hv3 : ∀ (q L c R q' L' c' R' : A),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs q) L) c) R)
        q') L') c') R' :
        Fin (n + 8) → A) ⟨n + 3, by omega⟩ = R := fun _ _ _ _ _ _ _ _ => by
    rw [snoc_lt (n := n + 7) _ _ (n + 3) (by omega), snoc_lt (n := n + 6) _ _ (n + 3) (by omega),
      snoc_lt (n := n + 5) _ _ (n + 3) (by omega), snoc_lt (n := n + 4) _ _ (n + 3) (by omega),
      snoc_eq (n := n + 3) _ _ (n + 3) rfl]
  have hv4 : ∀ (q L c R q' L' c' R' : A),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs q) L) c) R)
        q') L') c') R' :
        Fin (n + 8) → A) ⟨n + 4, by omega⟩ = q' := fun _ _ _ _ _ _ _ _ => by
    rw [snoc_lt (n := n + 7) _ _ (n + 4) (by omega), snoc_lt (n := n + 6) _ _ (n + 4) (by omega),
      snoc_lt (n := n + 5) _ _ (n + 4) (by omega), snoc_eq (n := n + 4) _ _ (n + 4) rfl]
  have hv5 : ∀ (q L c R q' L' c' R' : A),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs q) L) c) R)
        q') L') c') R' :
        Fin (n + 8) → A) ⟨n + 5, by omega⟩ = L' := fun _ _ _ _ _ _ _ _ => by
    rw [snoc_lt (n := n + 7) _ _ (n + 5) (by omega), snoc_lt (n := n + 6) _ _ (n + 5) (by omega),
      snoc_eq (n := n + 5) _ _ (n + 5) rfl]
  have hv6 : ∀ (q L c R q' L' c' R' : A),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs q) L) c) R)
        q') L') c') R' :
        Fin (n + 8) → A) ⟨n + 6, by omega⟩ = c' := fun _ _ _ _ _ _ _ _ => by
    rw [snoc_lt (n := n + 7) _ _ (n + 6) (by omega), snoc_eq (n := n + 6) _ _ (n + 6) rfl]
  have hv7 : ∀ (q L c R q' L' c' R' : A),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs q) L) c) R)
        q') L') c') R' :
        Fin (n + 8) → A) ⟨n + 7, by omega⟩ = R' := fun _ _ _ _ _ _ _ _ => by
    rw [snoc_eq (n := n + 7) _ _ (n + 7) rfl]
  constructor
  · rintro ⟨q, L, c, R, q', L', c', R', ⟨hu1, hu2⟩, hbr⟩
    simp only [hsnoc, bvarA, Term.realize_var, Sum.elim_inr,
      hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, realize_tZero] at hu1 hu2 hbr
    rcases hu1 with ⟨rfl, rfl, rfl, rfl⟩
    rcases hu2 with ⟨hq', hL', hc', hR'⟩
    rcases hbr with ⟨hq0, hzz'⟩ | ⟨φ, hmem, hφ⟩
    · left; exact ⟨hq0, hzz'⟩
    · right
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨qi, ⟨b, _, rfl⟩⟩
      refine ⟨qi, b, ?_⟩
      simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
        Term.realize_var, Sum.elim_inr, hv0, hv2, hv4, realize_numTerm] at hφ
      rcases hφ with ⟨⟨⟨hqi, hb⟩, hq'eq⟩, hdir⟩
      refine ⟨hqi, hb, ?_⟩
      cases hd : (M.trans qi b).dir with
      | left =>
        simp only [hd, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
          BoundedFormula.realize_bdEqual, realize_tAdd, realize_tMul, realize_tZero,
          Term.realize_var, Sum.elim_inr, hv1, hv3, hv5, hv6, hv7, realize_numTerm] at hdir
        rcases hdir with ⟨⟨hL_eq, hc'_bits⟩, hR'_eq⟩
        have hdm := (pa_divMod_two_iff hPA _ L' c').mpr ⟨hL_eq, hc'_bits⟩
        dsimp only; rw [hd]
        calc Term.realize (Sum.elim v xs) z' = cPairA A q' (cPairA A L' (cPairA A c' R')) := by
              rw [← hq', ← hL', ← hc', ← hR']
              simp only [pa_cPair_cUnpair hPA]
          _ = cPairA A (ofNatA A (stateToNat (M.trans qi b).next))
                (cPairA A (divA A (cFstA A (cSndA A vz)) (ofNatA A 2))
                  (cPairA A (modA A (cFstA A (cSndA A vz)) (ofNatA A 2))
                    (addA A (ofNatA A (if (M.trans qi b).write then 1 else 0))
                      (mulA A (ofNatA A 2) (cSndA A (cSndA A (cSndA A vz))))))) := by
              rw [hq'eq, hdm.1, hdm.2, hR'_eq]
      | right =>
        simp only [hd, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
          BoundedFormula.realize_bdEqual, realize_tAdd, realize_tMul, realize_tZero,
          Term.realize_var, Sum.elim_inr, hv1, hv3, hv5, hv6, hv7, realize_numTerm] at hdir
        rcases hdir with ⟨⟨hL'_eq, hR_eq⟩, hc'_bits⟩
        have hdm := (pa_divMod_two_iff hPA _ R' c').mpr ⟨hR_eq, hc'_bits⟩
        dsimp only; rw [hd]
        calc Term.realize (Sum.elim v xs) z' = cPairA A q' (cPairA A L' (cPairA A c' R')) := by
              rw [← hq', ← hL', ← hc', ← hR']
              simp only [pa_cPair_cUnpair hPA]
          _ = cPairA A (ofNatA A (stateToNat (M.trans qi b).next))
                (cPairA A (addA A (ofNatA A (if (M.trans qi b).write then 1 else 0))
                    (mulA A (ofNatA A 2) (cFstA A (cSndA A vz))))
                  (cPairA A (modA A (cSndA A (cSndA A (cSndA A vz))) (ofNatA A 2))
                    (divA A (cSndA A (cSndA A (cSndA A vz))) (ofNatA A 2)))) := by
              rw [hq'eq, hL'_eq, hdm.2, hdm.1]
  · intro hstep
    let q := cFstA A vz
    let L := cFstA A (cSndA A vz)
    let c := cFstA A (cSndA A (cSndA A vz))
    let R := cSndA A (cSndA A (cSndA A vz))
    let q' := cFstA A vz'
    let L' := cFstA A (cSndA A vz')
    let c' := cFstA A (cSndA A (cSndA A vz'))
    let R' := cSndA A (cSndA A (cSndA A vz'))
    refine ⟨q, L, c, R, q', L', c', R', ?_, ?_⟩
    · simp only [hsnoc, bvarA, Term.realize_var, Sum.elim_inr, hv0, hv1, hv2, hv3, hv4, hv5, hv6,
        hv7]
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
    · rcases hstep with ⟨hq0, hzz'⟩ | ⟨qi, b, hqi, hb, hdir⟩
      · left; simp only [hsnoc, bvarA, Term.realize_var, Sum.elim_inr, hv0, realize_tZero]
        exact ⟨hq0, hzz'⟩
      · right
        let tr := M.trans qi b
        let bNum : L_arith.Term (Empty ⊕ Fin (n + 8)) := numTerm (if b then 1 else 0)
        let q'Num : L_arith.Term (Empty ⊕ Fin (n + 8)) := numTerm (stateToNat tr.next)
        let wNum : L_arith.Term (Empty ⊕ Fin (n + 8)) := numTerm (if tr.write then 1 else 0)
        let dirF : L_arith.BoundedFormula Empty (n + 8) :=
          match tr.dir with
          | .left =>
            eqFA (bvarA ⟨n + 1, by omega⟩) (tAdd (tMul (numTerm 2) (bvarA ⟨n +
              5, by omega⟩)) (bvarA ⟨n + 6, by omega⟩)) ⊓
            (eqFA (bvarA ⟨n + 6, by omega⟩) tZero ⊔ eqFA (bvarA ⟨n + 6, by omega⟩) (numTerm 1)) ⊓
            eqFA (bvarA ⟨n + 7, by omega⟩) (tAdd wNum (tMul (numTerm 2) (bvarA ⟨n + 3, by omega⟩)))
          | .right =>
            eqFA (bvarA ⟨n + 5, by omega⟩) (tAdd wNum (tMul (numTerm 2) (bvarA ⟨n +
              1, by omega⟩))) ⊓
            eqFA (bvarA ⟨n + 3, by omega⟩) (tAdd (tMul (numTerm 2) (bvarA ⟨n +
              7, by omega⟩)) (bvarA ⟨n + 6, by omega⟩)) ⊓
            (eqFA (bvarA ⟨n + 6, by omega⟩) tZero ⊔ eqFA (bvarA ⟨n + 6, by omega⟩) (numTerm 1))
        refine ⟨eqFA (bvarA ⟨n, by omega⟩) (numTerm (qi.val + 1)) ⊓
          eqFA (bvarA ⟨n + 2, by omega⟩) bNum ⊓ eqFA (bvarA ⟨n + 4, by omega⟩) q'Num ⊓ dirF, ?_, ?_⟩
        · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
          exact ⟨qi, b, by cases b <;> simp, rfl⟩
        · dsimp only [bNum, q'Num, dirF]
          simp only [bvarA, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
            Term.realize_var, Sum.elim_inr, hv0, hv2, hv4, realize_numTerm]
          dsimp only at hdir
          cases hd : (M.trans qi b).dir with
          | left =>
            rw [hd] at hdir
            have hup := congrArg (cUnpairA A) hdir
            rw [pa_cUnpair_cPair hPA] at hup
            have hq'_eq : q' = ofNatA A (stateToNat (M.trans qi b).next) :=
              (Prod.ext_iff.mp hup).1
            have hrest' := congrArg (cUnpairA A) (Prod.ext_iff.mp hup).2
            rw [pa_cUnpair_cPair hPA] at hrest'
            have hL'_eq : L' = divA A L (ofNatA A 2) := (Prod.ext_iff.mp hrest').1
            have hcr' := congrArg (cUnpairA A) (Prod.ext_iff.mp hrest').2
            rw [pa_cUnpair_cPair hPA] at hcr'
            have hc'_eq : c' = modA A L (ofNatA A 2) := (Prod.ext_iff.mp hcr').1
            have hR'_eq : R' = addA A (ofNatA A (if (M.trans qi b).write then 1 else 0))
                (mulA A (ofNatA A 2) R) := (Prod.ext_iff.mp hcr').2
            have hdm := (pa_divMod_two_iff hPA L L' c').mp ⟨hL'_eq, hc'_eq⟩
            refine ⟨⟨⟨hqi, hb⟩, hq'_eq⟩, ?_⟩
            dsimp only [tr, wNum]
            simp only [BoundedFormula.realize_inf, BoundedFormula.realize_sup,
              BoundedFormula.realize_bdEqual, realize_tAdd, realize_tMul, realize_tZero,
              Term.realize_var, Sum.elim_inr, hv1, hv3, hv5, hv6, hv7, realize_numTerm,
              hdm.1, hdm.2, hR'_eq, and_self]
          | right =>
            rw [hd] at hdir
            have hup := congrArg (cUnpairA A) hdir
            rw [pa_cUnpair_cPair hPA] at hup
            have hq'_eq : q' = ofNatA A (stateToNat (M.trans qi b).next) :=
              (Prod.ext_iff.mp hup).1
            have hrest' := congrArg (cUnpairA A) (Prod.ext_iff.mp hup).2
            rw [pa_cUnpair_cPair hPA] at hrest'
            have hL'_eq : L' = addA A (ofNatA A (if (M.trans qi b).write then 1 else 0))
                (mulA A (ofNatA A 2) L) := (Prod.ext_iff.mp hrest').1
            have hcr' := congrArg (cUnpairA A) (Prod.ext_iff.mp hrest').2
            rw [pa_cUnpair_cPair hPA] at hcr'
            have hc'_eq : c' = modA A R (ofNatA A 2) := (Prod.ext_iff.mp hcr').1
            have hR'_eq : R' = divA A R (ofNatA A 2) := (Prod.ext_iff.mp hcr').2
            have hdm := (pa_divMod_two_iff hPA R R' c').mp ⟨hR'_eq, hc'_eq⟩
            refine ⟨⟨⟨hqi, hb⟩, hq'_eq⟩, ?_⟩
            dsimp only [tr, wNum]
            simp only [BoundedFormula.realize_inf, BoundedFormula.realize_sup,
              BoundedFormula.realize_bdEqual, realize_tAdd, realize_tMul, realize_tZero,
              Term.realize_var, Sum.elim_inr, hv1, hv3, hv5, hv6, hv7, realize_numTerm,
              hdm.1, hdm.2, hL'_eq, and_self]

theorem realize_haltingHistoryAt {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
    {N : ℕ} [NeZero N] (M : TM N) (k : A) :
    (haltingHistoryAt M).Realize default (Fin.snoc default k) ↔
      ∃ a b : A, IsHaltingHistoryA A M k a b := by
  simp only [haltingHistoryAt,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_fLt,
    realize_fBeta hPA, realize_fUnpack hPA, realize_fStep hPA, BoundedFormula.realize_bdEqual]
  have hsnoc38 : ∀ (xs : Fin 3 → A) (z q L c R : A) (t : L_arith.Term (Empty ⊕ Fin 3)),
      Term.realize (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z) q) L)
        c) R))
        (liftT (by omega) t) = Term.realize (Sum.elim default xs) t := fun xs z q L c R t =>
    realize_liftT_add (k := 5) t default xs
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z) q) L) c) R)
      (fun i => by
        have hi := i.isLt
        rw [snoc_lt (n := 7) _ _ i.val (by omega), snoc_lt (n := 6) _ _ i.val (by omega),
          snoc_lt (n := 5) _ _ i.val (by omega), snoc_lt (n := 4) _ _ i.val (by omega),
          snoc_lt (n := 3) _ _ i.val hi])
  have hsnoc34 : ∀ (xs : Fin 3 → A) (i : A) (t : L_arith.Term (Empty ⊕ Fin 3)),
      Term.realize (Sum.elim default (Fin.snoc xs i)) (liftT (Nat.le_succ 3) t) =
        Term.realize (Sum.elim default xs) t := fun xs i t => realize_liftT_succ t default xs i
  have hsnoc46 : ∀ (xs : Fin 4 → A) (z1 z2 : A) (t : L_arith.Term (Empty ⊕ Fin 4)),
      Term.realize (Sum.elim default (Fin.snoc (Fin.snoc xs z1) z2)) (liftT (by omega) t) =
        Term.realize (Sum.elim default xs) t := fun xs z1 z2 t =>
    realize_liftT_add (k := 2) t default xs (Fin.snoc (Fin.snoc xs z1) z2)
      (fun i => by
        have hi := i.isLt
        rw [snoc_lt (n := 5) _ _ i.val (by omega), snoc_lt (n := 4) _ _ i.val hi])
  have h3_0 : ∀ k a b : A, (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → A) k) a) b : Fin 3 →
    A) 0 = k := fun _ _ _ => by dsimp [Fin.snoc]
  have h3_1 : ∀ k a b : A, (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → A) k) a) b : Fin 3 →
    A) 1 = a := fun _ _ _ => by dsimp [Fin.snoc]
  have h3_2 : ∀ k a b : A, (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → A) k) a) b : Fin 3 →
    A) 2 = b := fun _ _ _ => by dsimp [Fin.snoc]
  have h4_3 : ∀ k a b i : A,
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → A) k) a) b) i : Fin 4 → A) 3 = i :=
    fun _ _ _ _ => by dsimp [Fin.snoc]
  have h6_4 : ∀ (xs : Fin 4 → A) (z1 z2 : A), (Fin.snoc (Fin.snoc xs z1) z2 : Fin 6 → A) 4 = z1 :=
    fun _ _ _ => by dsimp [Fin.snoc]
  have h6_5 : ∀ (xs : Fin 4 → A) (z1 z2 : A), (Fin.snoc (Fin.snoc xs z1) z2 : Fin 6 → A) 5 = z2 :=
    fun _ _ _ => by dsimp [Fin.snoc]
  have h8_3 : ∀ (xs : Fin 3 → A) (z q L c R : A),
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z) q) L) c) R : Fin 8 → A) 3 = z :=
    fun _ _ _ _ _ _ => by dsimp [Fin.snoc]
  have h8_4 : ∀ (xs : Fin 3 → A) (z q L c R : A),
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z) q) L) c) R : Fin 8 → A) 4 = q :=
    fun _ _ _ _ _ _ => by dsimp [Fin.snoc]
  have h8_5 : ∀ (xs : Fin 3 → A) (z q L c R : A),
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z) q) L) c) R : Fin 8 → A) 5 = L :=
    fun _ _ _ _ _ _ => by dsimp [Fin.snoc]
  have h8_6 : ∀ (xs : Fin 3 → A) (z q L c R : A),
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z) q) L) c) R : Fin 8 → A) 6 = c :=
    fun _ _ _ _ _ _ => by dsimp [Fin.snoc]
  have h8_7 : ∀ (xs : Fin 3 → A) (z q L c R : A),
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z) q) L) c) R : Fin 8 → A) 7 = R :=
    fun _ _ _ _ _ _ => by dsimp [Fin.snoc]
  constructor
  · rintro ⟨a, b, ⟨hinit, hsteps⟩, hhalt⟩
    rcases hinit with ⟨z0, q0, L0, c0, R0, ⟨⟨⟨⟨⟨hb0, hu0⟩, hq0⟩, hL0⟩, hc0⟩, hR0⟩⟩
    rcases hhalt with ⟨zk, qk, Lk, ck, Rk, ⟨⟨hbk, huk⟩, hqk⟩⟩
    simp only [bvarA, hsnoc38, Term.realize_var, realize_tZero, realize_numTerm, Sum.elim_inr,
      h3_0, h3_1, h3_2, h8_3, h8_4, h8_5, h8_6, h8_7] at hb0 hu0 hq0 hL0 hc0 hR0 hbk huk hqk
    have hinit_eq : betaA A a b (zeroA A) = initZConfigA A := by
      have hz0' : z0 = initZConfigA A := by
        have h1 : z0 = cPairA A q0 (cPairA A L0 (cPairA A c0 R0)) := by
          rcases hu0 with ⟨rfl, rfl, rfl, rfl⟩
          simp only [pa_cPair_cUnpair hPA]
        rw [h1, hq0, hL0, hc0, hR0]; rfl
      exact hb0.trans hz0'
    refine ⟨a, b, zk, ⟨hinit_eq, ?_, hbk⟩, ?_⟩
    · intro i hi
      have hi' : ltA A i k := by
        simpa only [bvarA, hsnoc34, Term.realize_var, Sum.elim_inr, h3_0, h4_3] using hi
      rcases hsteps i
        (by simpa only [bvarA, hsnoc34, Term.realize_var, Sum.elim_inr, h3_0, h4_3] using hi') with
        ⟨z1, z2, ⟨hb1, hb2⟩, hs12⟩
      simp only [bvarA, hsnoc46, hsnoc34, Term.realize_var, realize_tSucc, Sum.elim_inr,
        h3_1, h3_2, h4_3, h6_4, h6_5] at hb1 hb2 hs12
      rw [hb1, hb2]; exact hs12
    · exact huk.1.trans hqk
  · rintro ⟨a, b, zk, ⟨hinit, hsteps, hbk⟩, hhalted⟩
    refine ⟨a, b, ⟨?_, ?_⟩, ?_⟩
    · refine ⟨initZConfigA A, ofNatA A 1, zeroA A, zeroA A, zeroA A, ?_⟩
      have hup_init :
          cFstA A (initZConfigA A) = ofNatA A 1 ∧
          cFstA A (cSndA A (initZConfigA A)) = zeroA A ∧
          cFstA A (cSndA A (cSndA A (initZConfigA A))) = zeroA A ∧
          cSndA A (cSndA A (cSndA A (initZConfigA A))) = zeroA A := by
        have h1 :=
          pa_cUnpair_cPair hPA (ofNatA A 1) (cPairA A (zeroA A) (cPairA A (zeroA A) (zeroA A)))
        have h2 := pa_cUnpair_cPair hPA (zeroA A) (cPairA A (zeroA A) (zeroA A))
        have h3 := pa_cUnpair_cPair hPA (zeroA A) (zeroA A)
        simp only [initZConfigA, cFstA, cSndA, h1, h2, h3, and_self]
      simp only [bvarA, hsnoc38, Term.realize_var, realize_tZero, realize_numTerm, Sum.elim_inr,
        h3_1, h3_2, h8_3, h8_4, h8_5, h8_6, h8_7]
      exact ⟨⟨⟨⟨⟨hinit, hup_init⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩
    · intro i hi
      have hi' : ltA A i k := by
        simpa only [bvarA, hsnoc34, Term.realize_var, Sum.elim_inr, h3_0, h4_3] using hi
      refine ⟨betaA A a b i, betaA A a b (succA A i), ⟨?_, ?_⟩, ?_⟩
      · simp only [bvarA, hsnoc46, hsnoc34, Term.realize_var, Sum.elim_inr, h3_1, h3_2, h4_3, h6_4]
      · simp only [bvarA, hsnoc46, hsnoc34, Term.realize_var, realize_tSucc, Sum.elim_inr,
          h3_1, h3_2, h4_3, h6_5]
      · simp only [bvarA, Term.realize_var, Sum.elim_inr, h6_4, h6_5]
        exact hsteps i hi'
    · refine ⟨zk, zeroA A, cFstA A (cSndA A zk), cFstA A (cSndA A (cSndA A zk)),
        cSndA A (cSndA A (cSndA A zk)), ?_⟩
      simp only [bvarA, hsnoc38, Term.realize_var, realize_tZero, Sum.elim_inr,
        h3_0, h3_1, h3_2, h8_3, h8_4, h8_5, h8_6, h8_7]
      exact ⟨⟨hbk, ⟨hhalted, trivial, trivial, trivial⟩⟩, trivial⟩


theorem realize_sigma1Halts {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
    {N : ℕ} [NeZero N] (M : TM N) :
    (A ⊨ sigma1Halts M) ↔ ∃ k a b : A, IsHaltingHistoryA A M k a b := by
  simp only [Sentence.Realize, Formula.Realize, sigma1Halts, BoundedFormula.realize_ex,
    realize_haltingHistoryAt hPA]

theorem nat_models_sigma1Halts_iff {N : ℕ} [NeZero N] (M : TM N) :
    (ℕ ⊨ sigma1Halts M) ↔ M.Halts :=
  (realize_sigma1Halts nat_models_PA M).trans (nat_halts_iff_exists_history M).symm

end Sigma1SentenceSyntax

end TMArith

end OpenTuring.Arithmetic.Model.BinaryHistory
