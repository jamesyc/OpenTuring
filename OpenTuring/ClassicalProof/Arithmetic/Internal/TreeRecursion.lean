/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.ClassicalProof.Arithmetic.Internal.ModelBridge

/-! Definable recursion on internally coded trees in a model of arithmetic. -/

@[expose] public section

namespace OpenTuring.ClassicalProof.Arithmetic.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.PAM

section TreeRec

variable {M : Type*} [PAStructure M] [PAModel M]

/-- Decode the node code `c` from an entry `mPair c (mPair arg res)`. -/
noncomputable def entryC (e : PAM M) : PAM M := (mUnpair e).1

/-- Decode the auxiliary argument `arg` from an entry `mPair c (mPair arg res)`. -/
noncomputable def entryArg (e : PAM M) : PAM M := (mUnpair (mUnpair e).2).1

/-- Decode the result `res` from an entry `mPair c (mPair arg res)`. -/
noncomputable def entryRes (e : PAM M) : PAM M := (mUnpair (mUnpair e).2).2

@[simp] theorem entryC_pack (c arg res : PAM M) :
    entryC (mPair c (mPair arg res)) = c := by
  simp [entryC, mUnpair_mPair]

@[simp] theorem entryArg_pack (c arg res : PAM M) :
    entryArg (mPair c (mPair arg res)) = arg := by
  simp [entryArg, mUnpair_mPair]

@[simp] theorem entryRes_pack (c arg res : PAM M) :
    entryRes (mPair c (mPair arg res)) = res := by
  simp [entryRes, mUnpair_mPair]

theorem paFun_entryC {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun a ↦ entryC (f a)) :=
  paFun_mUnpair_fst hf

theorem paFun_entryArg {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun a ↦ entryArg (f a)) :=
  paFun_mUnpair_fst (paFun_mUnpair_snd hf)

theorem paFun_entryRes {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun a ↦ entryRes (f a)) :=
  paFun_mUnpair_snd (paFun_mUnpair_snd hf)

/-- Child lookup strictly below node `c` at trace index `j < i`. -/
def TreeLookup (a d i c c' arg' res' : PAM M) : Prop :=
  c' < c ∧ ∃ j : PAM M, j < i ∧ mBeta a d j = mPair c' (mPair arg' res')

/-- Convenience combinator proving `PADefN k` for `TreeLookup` instantiations. -/
theorem paDef_treeLookup {k : ℕ}
    {fa fd fi fc fc' farg' fres' : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hi : PAFunN k fi)
    (hc : PAFunN k fc) (hc' : PAFunN k fc') (harg' : PAFunN k farg') (hres' : PAFunN k fres') :
    PADefN k (fun xs ↦
      TreeLookup (fa xs) (fd xs) (fi xs) (fc xs) (fc' xs) (farg' xs) (fres' xs)) := by
  have hex := paDef_ex (paDef_and
    (paDef_lt (paFun_proj (Fin.last k)) (paFun_weaken hi))
    (paDef_eq
      (paFun_mBeta (paFun_weaken ha) (paFun_weaken hd) (paFun_proj (Fin.last k)))
      (paFun_mPair (paFun_weaken hc')
        (paFun_mPair (paFun_weaken harg') (paFun_weaken hres')))))
  refine paDef_and (paDef_lt hc' hc) (paDefN_congr (fun xs ↦ ?_) hex)
  simp only [Fin.snoc_last, Fin.init_snoc]

/-- Validity of a `β`-coded tree-recursion trace `(n, a, d)`: every entry `i < n` satisfies `Step`
against earlier entries `< i`. -/
def IsTreeTrace (Step : (PAM M → PAM M → PAM M → Prop) → PAM M → PAM M → PAM M → Prop)
    (n a d : PAM M) : Prop :=
  ∀ i : PAM M, i < n →
    let e := mBeta a d i
    Step (TreeLookup a d i (entryC e)) (entryC e) (entryArg e) (entryRes e)

theorem paDef_isTreeTrace
    {Step : (PAM M → PAM M → PAM M → Prop) → PAM M → PAM M → PAM M → Prop}
    (hStepDef : PADefN 3 (fun xs : Fin 3 → PAM M ↦
      let e := mBeta (xs 0) (xs 1) (xs 2)
      Step (TreeLookup (xs 0) (xs 1) (xs 2) (entryC e)) (entryC e) (entryArg e) (entryRes e))) :
    PADefN 3 (fun xs : Fin 3 → PAM M ↦ IsTreeTrace Step (xs 0) (xs 1) (xs 2)) := by
  have hre := paDef_reindex hStepDef ![(1 : Fin 4), 2, Fin.last 3]
  have hre' : PADefN 4 (fun ys : Fin 4 → PAM M ↦
      let e := mBeta (ys 1) (ys 2) (ys (Fin.last 3))
      Step (TreeLookup (ys 1) (ys 2) (ys (Fin.last 3)) (entryC e))
        (entryC e) (entryArg e) (entryRes e)) :=
    paDefN_congr (fun ys ↦ by rfl) hre
  exact paDef_all (paDef_imp (paDef_lt (paFun_proj (Fin.last 3)) (paFun_proj 0)) hre')

/-- Package defining a bounded tree-recursive function in `PAM M`. -/
structure TreeRecSpec (M : Type*) [PAStructure M] [PAModel M] where
  /-- One-step relation given a child-lookup predicate `L c' arg' res'`. -/
  Step : (PAM M → PAM M → PAM M → Prop) → PAM M → PAM M → PAM M → Prop
  /-- Monotonicity of `Step` in lookups strictly below `c`. -/
  mono : ∀ {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M},
    (∀ c' arg' res', c' < c → L₁ c' arg' res' → L₂ c' arg' res') →
    Step L₁ c arg res → Step L₂ c arg res
  /-- Determinism of `Step` whenever child lookups agree functionally below `c`. -/
  det : ∀ {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M},
    (∀ c' arg' s₁ s₂, c' < c → L₁ c' arg' s₁ → L₂ c' arg' s₂ → s₁ = s₂) →
    Step L₁ c arg r₁ → Step L₂ c arg r₂ → r₁ = r₂
  /-- First-order definability of a single trace entry. -/
  def3 : PADefN 3 (fun xs : Fin 3 → PAM M ↦
    let e := mBeta (xs 0) (xs 1) (xs 2)
    Step (TreeLookup (xs 0) (xs 1) (xs 2) (entryC e)) (entryC e) (entryArg e) (entryRes e))
  /-- Inductive step constructing a trace for `(c, arg)` from traces for smaller nodes `c' < c`. -/
  step_ex : ∀ c arg : PAM M,
    (∀ c' < c, ∀ arg' : PAM M, ∃ n a d res : PAM M,
      IsTreeTrace Step (n + 1) a d ∧ mBeta a d n = mPair c' (mPair arg' res)) →
    ∃ n a d res : PAM M,
      IsTreeTrace Step (n + 1) a d ∧ mBeta a d n = mPair c (mPair arg res)

/-- Singleton trace for base cases (zero recursive calls). -/
theorem treeTrace_singleton {Step : (PAM M → PAM M → PAM M → Prop) → PAM M → PAM M → PAM M → Prop}
    (hmono : ∀ {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M},
      (∀ c' arg' res', c' < c → L₁ c' arg' res' → L₂ c' arg' res') →
      Step L₁ c arg res → Step L₂ c arg res)
    (c arg res : PAM M)
    (hstep : Step (fun _ _ _ ↦ False) c arg res) :
    ∃ n a d res' : PAM M,
      IsTreeTrace Step (n + 1) a d ∧ mBeta a d n = mPair c (mPair arg res') ∧ res' = res := by
  obtain ⟨a, d, _, h0⟩ := mBeta_snoc (0 : PAM M) 0 0 (mPair c (mPair arg res))
  refine ⟨0, a, d, res, fun i hi ↦ ?_, h0, rfl⟩
  have hi0 : i = 0 := le_zero_iff_pam.mp (lt_add_one_iff_le.mp hi)
  subst hi0
  simp only [h0, entryC_pack, entryArg_pack, entryRes_pack]
  exact hmono (fun _ _ _ _ h ↦ h.elim) hstep

/-- Extend a child trace `(n₁ + 1, a₁, d₁)` by appending `(c, arg, res)` at index `n₁ + 1`. -/
theorem treeTrace_extend1 {Step : (PAM M → PAM M → PAM M → Prop) → PAM M → PAM M → PAM M → Prop}
    (hmono : ∀ {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M},
      (∀ c' arg' res', c' < c → L₁ c' arg' res' → L₂ c' arg' res') →
      Step L₁ c arg res → Step L₂ c arg res)
    {n₁ a₁ d₁ c₁ arg₁ res₁ : PAM M}
    (ht₁ : IsTreeTrace Step (n₁ + 1) a₁ d₁)
    (hl₁ : mBeta a₁ d₁ n₁ = mPair c₁ (mPair arg₁ res₁))
    (c arg res : PAM M) (hc₁ : c₁ < c)
    (hstep : ∀ L : PAM M → PAM M → PAM M → Prop,
      L c₁ arg₁ res₁ → Step L c arg res) :
    ∃ n a d res' : PAM M,
      IsTreeTrace Step (n + 1) a d ∧ mBeta a d n = mPair c (mPair arg res') ∧ res' = res := by
  obtain ⟨a, d, hprev, hlast⟩ := mBeta_snoc (n₁ + 1) a₁ d₁ (mPair c (mPair arg res))
  refine ⟨n₁ + 1, a, d, res, fun i hi ↦ ?_, hlast, rfl⟩
  rcases le_iff_lt_or_eq.mp (lt_add_one_iff_le.mp hi) with hilt | rfl
  · have hi_eq : mBeta a d i = mBeta a₁ d₁ i := hprev i hilt
    have htr := ht₁ i hilt
    simp only [hi_eq]
    refine hmono (fun c' arg' s' _ hlook ↦ ?_) htr
    rcases hlook with ⟨hc', j, hj, hbj⟩
    exact ⟨hc', j, hj, by rw [hprev j (lt_trans hj hilt), hbj]⟩
  · simp only [hlast, entryC_pack, entryArg_pack, entryRes_pack]
    refine hstep _ ⟨hc₁, n₁, lt_succ_self_pam n₁, ?_⟩
    rw [hprev n₁ (lt_succ_self_pam n₁), hl₁]

/-- Concatenate two child traces `(n₁ + 1, a₁, d₁)` and `(n₂ + 1, a₂, d₂)` and append
`(c, arg, res)` at index `n₁ + 1 + (n₂ + 1)`. -/
theorem treeTrace_extend2 {Step : (PAM M → PAM M → PAM M → Prop) → PAM M → PAM M → PAM M → Prop}
    (hmono : ∀ {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M},
      (∀ c' arg' res', c' < c → L₁ c' arg' res' → L₂ c' arg' res') →
      Step L₁ c arg res → Step L₂ c arg res)
    {n₁ a₁ d₁ c₁ arg₁ res₁ : PAM M}
    {n₂ a₂ d₂ c₂ arg₂ res₂ : PAM M}
    (ht₁ : IsTreeTrace Step (n₁ + 1) a₁ d₁)
    (hl₁ : mBeta a₁ d₁ n₁ = mPair c₁ (mPair arg₁ res₁))
    (ht₂ : IsTreeTrace Step (n₂ + 1) a₂ d₂)
    (hl₂ : mBeta a₂ d₂ n₂ = mPair c₂ (mPair arg₂ res₂))
    (c arg res : PAM M) (hc₁ : c₁ < c) (hc₂ : c₂ < c)
    (hstep : ∀ L : PAM M → PAM M → PAM M → Prop,
      L c₁ arg₁ res₁ → L c₂ arg₂ res₂ → Step L c arg res) :
    ∃ n a d res' : PAM M,
      IsTreeTrace Step (n + 1) a d ∧ mBeta a d n = mPair c (mPair arg res') ∧ res' = res := by
  let N := (n₁ + 1) + (n₂ + 1)
  obtain ⟨ac, dc, hL, hR⟩ := mBeta_concat (n₁ + 1) a₁ d₁ (n₂ + 1) a₂ d₂
  obtain ⟨a, d, hprev, hlast⟩ := mBeta_snoc N ac dc (mPair c (mPair arg res))
  refine ⟨N, a, d, res, fun i hi ↦ ?_, hlast, rfl⟩
  rcases le_iff_lt_or_eq.mp (lt_add_one_iff_le.mp hi) with hilt | rfl
  · by_cases hi1 : i < n₁ + 1
    · have hi_eq : mBeta a d i = mBeta a₁ d₁ i :=
        (hprev i hilt).trans (hL i hi1)
      have htr := ht₁ i hi1
      simp only [hi_eq]
      refine hmono (fun c' arg' s' _ hlook ↦ ?_) htr
      rcases hlook with ⟨hc', j, hj, hbj⟩
      have hjN : j < N := lt_trans hj (lt_of_lt_of_le hi1 (le_add_right_pam _ _))
      exact ⟨hc', j, hj, by rw [hprev j hjN, hL j (lt_trans hj hi1), hbj]⟩
    · have hge : n₁ + 1 ≤ i := le_of_not_gt hi1
      rcases hge with ⟨k, hk⟩
      have hk_lt : k < n₂ + 1 := by
        have hlt : (n₁ + 1) + k < (n₁ + 1) + (n₂ + 1) := by rw [hk]; exact hilt
        rcases hlt with ⟨r, hr⟩
        exact ⟨r, (add_left_inj_pam (n₁ + 1)).mp (by rw [← hr]; ring)⟩
      have hi_eq : mBeta a d i = mBeta a₂ d₂ k := by
        rw [hprev i hilt, ← hk, hR k hk_lt]
      have htr := ht₂ k hk_lt
      simp only [hi_eq]
      refine hmono (fun c' arg' s' _ hlook ↦ ?_) htr
      rcases hlook with ⟨hc', j, hj, hbj⟩
      have hjN : (n₁ + 1) + j < N := add_lt_add_left_pam (lt_trans hj hk_lt) (n₁ + 1)
      have hji : (n₁ + 1) + j < i := by rw [← hk]; exact add_lt_add_left_pam hj (n₁ + 1)
      exact ⟨hc', (n₁ + 1) + j, hji, by rw [hprev _ hjN, hR j (lt_trans hj hk_lt), hbj]⟩
  · simp only [hlast, entryC_pack, entryArg_pack, entryRes_pack]
    have hl1' : TreeLookup a d N c c₁ arg₁ res₁ := by
      have h1N : n₁ < N := lt_of_lt_of_le (lt_succ_self_pam n₁) (le_add_right_pam _ _)
      refine ⟨hc₁, n₁, h1N, ?_⟩
      rw [hprev n₁ h1N, hL n₁ (lt_succ_self_pam n₁), hl₁]
    have hl2' : TreeLookup a d N c c₂ arg₂ res₂ := by
      have h2N : (n₁ + 1) + n₂ < N := add_lt_add_left_pam (lt_succ_self_pam n₂) (n₁ + 1)
      refine ⟨hc₂, (n₁ + 1) + n₂, h2N, ?_⟩
      rw [hprev _ h2N, hR n₂ (lt_succ_self_pam n₂), hl₂]
    exact hstep _ hl1' hl2'

private theorem paDef6_traceAt3 (S : TreeRecSpec M) :
    PADefN 6 (fun xs : Fin 6 → PAM M ↦ IsTreeTrace S.Step (xs 3 + 1) (xs 4) (xs 5)) := by
  have h7 := paDef_reindex (paDef_isTreeTrace S.def3) ![Fin.last 6, (4 : Fin 7), 5]
  have h6 := paDef_ex (paDef_and
    (paDef_eq (paFun_proj (Fin.last 6)) (paFun_add (paFun_proj 3) (paFun_const 1))) h7)
  refine paDefN_congr (fun xs ↦ ?_) h6
  constructor
  · rintro ⟨n1, hn1, ht⟩
    simp only [Fin.snoc_last] at hn1
    have h4 : (Fin.snoc xs n1 : Fin 7 → PAM M) 4 = xs 4 := by
      rw [show (4 : Fin 7) = (4 : Fin 6).castSucc from rfl, Fin.snoc_castSucc]
    have h5 : (Fin.snoc xs n1 : Fin 7 → PAM M) 5 = xs 5 := by
      rw [show (5 : Fin 7) = (5 : Fin 6).castSucc from rfl, Fin.snoc_castSucc]
    have h6' : (Fin.snoc xs n1 : Fin 7 → PAM M) (Fin.last 6) = n1 := Fin.snoc_last _ _
    change IsTreeTrace S.Step ((Fin.snoc xs n1 : Fin 7 → PAM M) (Fin.last 6))
      ((Fin.snoc xs n1 : Fin 7 → PAM M) 4) ((Fin.snoc xs n1 : Fin 7 → PAM M) 5) at ht
    rw [h4, h5, h6', hn1] at ht
    exact ht
  · intro ht
    refine ⟨xs 3 + 1, ?_, ?_⟩
    · rw [Fin.snoc_last, show (3 : Fin 7) = (3 : Fin 6).castSucc from rfl, Fin.snoc_castSucc]
    · have h4 : (Fin.snoc xs (xs 3 + 1) : Fin 7 → PAM M) 4 = xs 4 := by
        rw [show (4 : Fin 7) = (4 : Fin 6).castSucc from rfl, Fin.snoc_castSucc]
      have h5 : (Fin.snoc xs (xs 3 + 1) : Fin 7 → PAM M) 5 = xs 5 := by
        rw [show (5 : Fin 7) = (5 : Fin 6).castSucc from rfl, Fin.snoc_castSucc]
      have h6' : (Fin.snoc xs (xs 3 + 1) : Fin 7 → PAM M) (Fin.last 6) = xs 3 + 1 :=
        Fin.snoc_last _ _
      change IsTreeTrace S.Step ((Fin.snoc xs (xs 3 + 1) : Fin 7 → PAM M) (Fin.last 6))
        ((Fin.snoc xs (xs 3 + 1) : Fin 7 → PAM M) 4) ((Fin.snoc xs (xs 3 + 1) : Fin 7 → PAM M) 5)
      rw [h4, h5, h6']
      exact ht

private theorem paDef3_evalBody (S : TreeRecSpec M) :
    PADefN 3 (fun xs : Fin 3 → PAM M ↦
      ∃ n a d : PAM M,
        IsTreeTrace S.Step (n + 1) a d ∧
        mBeta a d n = mPair (xs 0) (mPair (xs 1) (xs 2))) := by
  have hbody : PADefN 6 (fun xs : Fin 6 → PAM M ↦
      IsTreeTrace S.Step (xs 3 + 1) (xs 4) (xs 5) ∧
      mBeta (xs 4) (xs 5) (xs 3) = mPair (xs 0) (mPair (xs 1) (xs 2))) :=
    paDef_and (paDef6_traceAt3 S)
      (paDef_eq (paFun_mBeta (paFun_proj 4) (paFun_proj 5) (paFun_proj 3))
        (paFun_mPair (paFun_proj 0) (paFun_mPair (paFun_proj 1) (paFun_proj 2))))
  refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex (paDef_ex hbody)))
  refine exists_congr fun n ↦ exists_congr fun a ↦ exists_congr fun d ↦ ?_
  have h0 : (Fin.snoc (Fin.snoc (Fin.snoc xs n) a) d : Fin 6 → PAM M) 0 = xs 0 := by
    rw [show (0 : Fin 6) = (0 : Fin 3).castSucc.castSucc.castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  have h1 : (Fin.snoc (Fin.snoc (Fin.snoc xs n) a) d : Fin 6 → PAM M) 1 = xs 1 := by
    rw [show (1 : Fin 6) = (1 : Fin 3).castSucc.castSucc.castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  have h2 : (Fin.snoc (Fin.snoc (Fin.snoc xs n) a) d : Fin 6 → PAM M) 2 = xs 2 := by
    rw [show (2 : Fin 6) = (2 : Fin 3).castSucc.castSucc.castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  have h3 : (Fin.snoc (Fin.snoc (Fin.snoc xs n) a) d : Fin 6 → PAM M) 3 = n := by
    rw [show (3 : Fin 6) = (Fin.last 3).castSucc.castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have h4 : (Fin.snoc (Fin.snoc (Fin.snoc xs n) a) d : Fin 6 → PAM M) 4 = a := by
    rw [show (4 : Fin 6) = (Fin.last 4).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last]
  have h5 : (Fin.snoc (Fin.snoc (Fin.snoc xs n) a) d : Fin 6 → PAM M) 5 = d :=
    Fin.snoc_last _ _
  rw [h0, h1, h2, h3, h4, h5]

/-- Every pair `(c, arg)` admits a valid evaluation trace for `S`. -/
theorem TreeRecSpec.exists_trace (S : TreeRecSpec M) (c arg : PAM M) :
    ∃ n a d res : PAM M,
      IsTreeTrace S.Step (n + 1) a d ∧ mBeta a d n = mPair c (mPair arg res) := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ arg₀ : PAM M,
      ∃ n a d res : PAM M,
        IsTreeTrace S.Step (n + 1) a d ∧ mBeta a d n = mPair c₀ (mPair arg₀ res)) := by
    have hex2 : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        ∃ res n a d : PAM M,
          IsTreeTrace S.Step (n + 1) a d ∧ mBeta a d n = mPair (xs 0) (mPair (xs 1) res)) :=
      paDef_ex (paDef3_evalBody S)
    have hex2' : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        ∃ n a d res : PAM M,
          IsTreeTrace S.Step (n + 1) a d ∧ mBeta a d n = mPair (xs 0) (mPair (xs 1) res)) := by
      refine paDefN_congr (fun xs ↦ ?_) hex2
      exact ⟨fun ⟨res, n, a, d, h⟩ ↦ ⟨n, a, d, res, h⟩,
        fun ⟨n, a, d, res, h⟩ ↦ ⟨res, n, a, d, h⟩⟩
    refine paDefN_congr (fun a ↦ ?_) (paDef_all hex2')
    refine forall_congr' fun arg₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  exact strong_ind1 hdef
    (fun c₀ ih arg₀ ↦ S.step_ex c₀ arg₀ (fun c' hc' arg' ↦ ih c' hc' arg')) c arg

/-- Any two valid traces containing `(c, arg, res₁)` and `(c, arg, res₂)` agree (`res₁ = res₂`). -/
theorem TreeRecSpec.unique (S : TreeRecSpec M) :
    ∀ c arg res₁ res₂ : PAM M,
      (∀ {n₁ a₁ d₁ i₁ n₂ a₂ d₂ i₂ : PAM M},
        IsTreeTrace S.Step n₁ a₁ d₁ → i₁ < n₁ → mBeta a₁ d₁ i₁ = mPair c (mPair arg res₁) →
        IsTreeTrace S.Step n₂ a₂ d₂ → i₂ < n₂ → mBeta a₂ d₂ i₂ = mPair c (mPair arg res₂) →
        res₁ = res₂) := by
  intro c
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ arg res₁ res₂ n₁ a₁ d₁ i₁ n₂ a₂ d₂ i₂ : PAM M,
      IsTreeTrace S.Step n₁ a₁ d₁ → i₁ < n₁ → mBeta a₁ d₁ i₁ = mPair c₀ (mPair arg res₁) →
      IsTreeTrace S.Step n₂ a₂ d₂ → i₂ < n₂ → mBeta a₂ d₂ i₂ = mPair c₀ (mPair arg res₂) →
      res₁ = res₂) := by
    have htr1 := paDef_reindex (paDef_isTreeTrace S.def3) ![(4 : Fin 12), 5, 6]
    have htr2 := paDef_reindex (paDef_isTreeTrace S.def3) ![(8 : Fin 12), 9, 10]
    have hbody12 : PADefN 12 (fun xs : Fin 12 → PAM M ↦
        IsTreeTrace S.Step (xs 4) (xs 5) (xs 6) →
        xs 7 < xs 4 →
        mBeta (xs 5) (xs 6) (xs 7) = mPair (xs 0) (mPair (xs 1) (xs 2)) →
        IsTreeTrace S.Step (xs 8) (xs 9) (xs 10) →
        xs 11 < xs 8 →
        mBeta (xs 9) (xs 10) (xs 11) = mPair (xs 0) (mPair (xs 1) (xs 3)) →
        xs 2 = xs 3) :=
      paDef_imp (paDefN_congr (fun _ ↦ by rfl) htr1)
        (paDef_imp (paDef_lt (paFun_proj 7) (paFun_proj 4))
          (paDef_imp
            (paDef_eq (paFun_mBeta (paFun_proj 5) (paFun_proj 6) (paFun_proj 7))
              (paFun_mPair (paFun_proj 0) (paFun_mPair (paFun_proj 1) (paFun_proj 2))))
            (paDef_imp (paDefN_congr (fun _ ↦ by rfl) htr2)
              (paDef_imp (paDef_lt (paFun_proj 11) (paFun_proj 8))
                (paDef_imp
                  (paDef_eq (paFun_mBeta (paFun_proj 9) (paFun_proj 10) (paFun_proj 11))
                    (paFun_mPair (paFun_proj 0) (paFun_mPair (paFun_proj 1) (paFun_proj 3))))
                  (paDef_eq (paFun_proj 2) (paFun_proj 3)))))))
    have h1 := paDef_all (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all
      (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all hbody12))))))))))
    refine paDefN_congr (fun a ↦ ?_) h1
    refine forall_congr' fun arg ↦ forall_congr' fun res₁ ↦ forall_congr' fun res₂ ↦
      forall_congr' fun n₁ ↦ forall_congr' fun a₁ ↦ forall_congr' fun d₁ ↦
      forall_congr' fun i₁ ↦ forall_congr' fun n₂ ↦ forall_congr' fun a₂ ↦
      forall_congr' fun d₂ ↦ forall_congr' fun i₂ ↦ ?_
    let f12 : Fin 12 → PAM M :=
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc a arg) res₁) res₂)
          n₁) a₁) d₁) i₁) n₂) a₂) d₂) i₂
    have hf0 : f12 0 = a 0 := by
      dsimp only [f12]
      rw [show (0 : Fin 12) =
        Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc
          (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc
            (Fin.castSucc (0 : Fin 1)))))))))))
        from rfl]
      simp only [Fin.snoc_castSucc]
    have hf1 : f12 1 = arg := by
      dsimp only [f12]
      rw [show (1 : Fin 12) =
        (Fin.last
        1).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
        from rfl]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hf2 : f12 2 = res₁ := by
      dsimp only [f12]
      rw [show (2 : Fin 12) =
        (Fin.last
        2).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
        from rfl]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hf3 : f12 3 = res₂ := by
      dsimp only [f12]
      rw [show (3 : Fin 12) =
        (Fin.last 3).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
        from rfl]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hf4 : f12 4 = n₁ := by
      dsimp only [f12]
      rw [show (4 : Fin 12) =
        (Fin.last 4).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc from rfl]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hf5 : f12 5 = a₁ := by
      dsimp only [f12]
      rw [show (5 : Fin 12) =
        (Fin.last 5).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc from rfl]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hf6 : f12 6 = d₁ := by
      dsimp only [f12]
      rw [show (6 : Fin 12) = (Fin.last 6).castSucc.castSucc.castSucc.castSucc.castSucc from rfl]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hf7 : f12 7 = i₁ := by
      dsimp only [f12]
      rw [show (7 : Fin 12) = (Fin.last 7).castSucc.castSucc.castSucc.castSucc from rfl]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hf8 : f12 8 = n₂ := by
      dsimp only [f12]
      rw [show (8 : Fin 12) = (Fin.last 8).castSucc.castSucc.castSucc from rfl]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hf9 : f12 9 = a₂ := by
      dsimp only [f12]
      rw [show (9 : Fin 12) = (Fin.last 9).castSucc.castSucc from rfl]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hf10 : f12 10 = d₂ := by
      dsimp only [f12]
      rw [show (10 : Fin 12) = (Fin.last 10).castSucc from rfl]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hf11 : f12 11 = i₂ := Fin.snoc_last _ _
    change (IsTreeTrace S.Step (f12 4) (f12 5) (f12 6) →
        f12 7 < f12 4 →
        mBeta (f12 5) (f12 6) (f12 7) = mPair (f12 0) (mPair (f12 1) (f12 2)) →
        IsTreeTrace S.Step (f12 8) (f12 9) (f12 10) →
        f12 11 < f12 8 →
        mBeta (f12 9) (f12 10) (f12 11) = mPair (f12 0) (mPair (f12 1) (f12 3)) →
        f12 2 = f12 3) ↔ _
    rw [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11]
  exact strong_ind1 hdef (fun c₀ ih arg res₁ res₂ n₁ a₁ d₁ i₁ n₂ a₂ d₂ i₂
      ht₁ hi₁ hb₁ ht₂ hi₂ hb₂ ↦ by
    have hs₁ := ht₁ i₁ hi₁
    have hs₂ := ht₂ i₂ hi₂
    simp only [hb₁, entryC_pack, entryArg_pack, entryRes_pack] at hs₁
    simp only [hb₂, entryC_pack, entryArg_pack, entryRes_pack] at hs₂
    refine S.det (fun c' arg' s₁ s₂ hc' hl₁ hl₂ ↦ ?_) hs₁ hs₂
    rcases hl₁ with ⟨_, j₁, hj₁, hbj₁⟩
    rcases hl₂ with ⟨_, j₂, hj₂, hbj₂⟩
    exact ih c' hc' arg' s₁ s₂ n₁ a₁ d₁ j₁ n₂ a₂ d₂ j₂
      ht₁ (lt_trans hj₁ hi₁) hbj₁ ht₂ (lt_trans hj₂ hi₂) hbj₂) c

/-- The total bounded tree-recursive function evaluated inside `PAM M`. -/
noncomputable def TreeRecSpec.eval (S : TreeRecSpec M) (c arg : PAM M) : PAM M :=
  (S.exists_trace c arg).choose_spec.choose_spec.choose_spec.choose

/-- Graph characterization of `S.eval c arg = res`. -/
theorem TreeRecSpec.eval_eq_iff (S : TreeRecSpec M) (c arg res : PAM M) :
    S.eval c arg = res ↔
      ∃ n a d : PAM M, IsTreeTrace S.Step (n + 1) a d ∧ mBeta a d n = mPair c (mPair arg res) := by
  constructor
  · rintro rfl
    rcases (S.exists_trace c arg).choose_spec.choose_spec.choose_spec.choose_spec with ⟨ht, hb⟩
    exact ⟨_, _, _, ht, hb⟩
  · rintro ⟨n, a, d, ht, hb⟩
    have hw := (S.exists_trace c arg).choose_spec.choose_spec.choose_spec.choose_spec
    rcases hw with ⟨htw, hbw⟩
    exact S.unique c arg _ res htw (lt_succ_self_pam _) hbw ht (lt_succ_self_pam _) hb

/-- `S.eval` satisfies the recursive step equation on the lookup `fun c' arg' res' ↦ c' < c ∧ S.eval
c' arg' = res'`. -/
theorem TreeRecSpec.spec (S : TreeRecSpec M) (c arg : PAM M) :
    S.Step (fun c' arg' res' ↦ c' < c ∧ S.eval c' arg' = res') c arg (S.eval c arg) := by
  obtain ⟨n, a, d, ht, hb⟩ := (S.eval_eq_iff c arg (S.eval c arg)).mp rfl
  have hs := ht n (lt_succ_self_pam n)
  simp only [hb, entryC_pack, entryArg_pack, entryRes_pack] at hs
  refine S.mono (fun c' arg' res' hc' hlook ↦ ?_) hs
  rcases hlook with ⟨_, j, hj, hbj⟩
  have htr : ∃ n' a' d' : PAM M,
      IsTreeTrace S.Step (n' + 1) a' d' ∧ mBeta a' d' n' = mPair c' (mPair arg' res') := by
    obtain ⟨n', a', d', r', ht', hb'⟩ := S.exists_trace c' arg'
    have hrr : r' = res' := S.unique c' arg' r' res' ht' (lt_succ_self_pam n') hb' ht
      (lt_trans hj (lt_succ_self_pam n)) hbj
    subst hrr
    exact ⟨n', a', d', ht', hb'⟩
  exact ⟨hc', (S.eval_eq_iff c' arg' res').mpr htr⟩

/-- First-order definability of `S.eval` inside `PAM M`. -/
theorem TreeRecSpec.paFun (S : TreeRecSpec M) :
    PAFunN 2 (fun xs : Fin 2 → PAM M ↦ S.eval (xs 0) (xs 1)) := by
  refine paDefN_congr (fun xs ↦ ?_) (paDef3_evalBody S)
  have hiff := (S.eval_eq_iff (xs 0) (xs 1) (xs 2)).symm.trans eq_comm
  simpa [Fin.init] using hiff

/-- Convenience `PAFunN k` wrapper for evaluating any `TreeRecSpec` on `k`-ary terms. -/
theorem TreeRecSpec.paFun_app (S : TreeRecSpec M) {k : ℕ}
    {fc farg : (Fin k → PAM M) → PAM M} (hc : PAFunN k fc) (harg : PAFunN k farg) :
    PAFunN k (fun xs ↦ S.eval (fc xs) (farg xs)) :=
  PAM.paFun_app (gs := ![fc, farg]) S.paFun
    (Fin.cases hc (Fin.cases harg (fun i => i.elim0)))

end TreeRec

end OpenTuring.ClassicalProof.Arithmetic.Internal
