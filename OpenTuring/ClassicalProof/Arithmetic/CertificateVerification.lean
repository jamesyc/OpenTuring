/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Arithmetic

/-! Formula coding, proof-certificate verification, and enumeration predicates in an arbitrary
first-order PA model. -/

@[expose] public section

namespace OpenTuring.Arithmetic.Model
open OpenTuring.FirstOrder
open OpenTuring.Calculus.CGB2

open _root_.FirstOrder _root_.FirstOrder.Language

/-! ## 2. 4-Tag Coded Calculus `C_NEQ + G_B2` and Bounded Proof Certificates `CertC` -/

section CodedCalculusA

section CodecPA

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_left_le_cI (a b : A) : leA A a (cIA A a b) :=
  pa_le_trans hPA (pa_left_le_pairC hPA a b)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ ((pa_ofNat_lt_iff hPA).mpr
      (by decide : 0 < 4)))
      (pa_le_add_self_right _ _))

theorem pa_right_le_cI (a b : A) : leA A b (cIA A a b) :=
  pa_le_trans hPA (pa_right_le_pairC hPA a b)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ ((pa_ofNat_lt_iff hPA).mpr
      (by decide : 0 < 4)))
      (pa_le_add_self_right _ _))

theorem pa_left_le_cQ (d a : A) : leA A d (cQA A d a) :=
  pa_le_trans hPA (pa_right_le_pairC hPA a d)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ ((pa_ofNat_lt_iff hPA).mpr
      (by decide : 0 < 4)))
      (pa_le_add_self_right _ _))

theorem pa_right_le_cQ (d a : A) : leA A a (cQA A d a) :=
  pa_le_trans hPA (pa_left_le_pairC hPA a d)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ ((pa_ofNat_lt_iff hPA).mpr
      (by decide : 0 < 4)))
      (pa_le_add_self_right _ _))

end CodecPA

/-! ### `β`-Coded Hilbert Proof Certificates (`CertC` & `CProofA`) -/

/-- Valid single step at index `i` of a `β`-coded `C_NEQ + G_B2` derivation `(a, b)`. -/
noncomputable def IsCProofStepA (A : Type*) [L_arith.Structure A] (a b i : A) : Prop :=
  let s := betaA A a b i
  s = zeroA A ∨
  (∃ a₀ d₀ h₀ : A, leA A a₀ s ∧ leA A d₀ s ∧ leA A h₀ s ∧ s = cAxA16A A a₀ d₀ h₀) ∨
  (∃ d₀ h₀ : A, leA A d₀ s ∧ leA A h₀ s ∧ s = cAxA2A A d₀ h₀) ∨
  (∃ a₀ d₀ h₀ : A, leA A a₀ s ∧ leA A d₀ s ∧ leA A h₀ s ∧ s = cAxA5'A A a₀ d₀ h₀) ∨
  (∃ a₀ d₀ h₀ u₀ : A, leA A a₀ s ∧ leA A d₀ s ∧ leA A h₀ s ∧ leA A u₀ d₀ ∧
    s = cAxA7A A a₀ d₀ h₀ u₀) ∨
  (∃ a₀ d₀ h₀ : A, leA A a₀ s ∧ leA A d₀ s ∧ leA A h₀ s ∧ a₀ ≠ d₀ ∧ a₀ ≠ h₀ ∧
    s = cAxGA A a₀ d₀ h₀) ∨
  (∃ j₁ j₂ : A, ltA A j₁ i ∧ ltA A j₂ i ∧ betaA A a b j₁ = cIA A (betaA A a b j₂) s) ∨
  (∃ j d₀ : A, ltA A j i ∧ leA A d₀ s ∧ s = cQA A d₀ (betaA A a b j))

/-- Bounded `C_NEQ + G_B2` proof certificate `CertC A n φ`: `n` encodes `(len, a, b)` proving `φ`.
-/
noncomputable def CertC (A : Type*) [L_arith.Structure A] (n φ : A) : Prop :=
  let len := cFstA A n
  let a := cFstA A (cSndA A n)
  let b := cSndA A (cSndA A n)
  (∀ i : A, leA A i len → IsCProofStepA A a b i) ∧ betaA A a b len = φ

/-- Internal provability in `C_NEQ + G_B2` inside `A`: `∃ n, CertC A n φ`. -/
def CProofA (A : Type*) [L_arith.Structure A] (φ : A) : Prop :=
  ∃ n : A, CertC A n φ

/-- A certificate for the distinguished contradiction code in the internal calculus. -/
def CInconsistentA (A : Type*) [L_arith.Structure A] : Prop :=
  CProofA A (ofNatA A 1)

end CodedCalculusA

/-! ## 3. 3-Command Proof-Word Enumerator (`SHIFT`, `MP`, `AX`) and Proof Compilation in `A ⊨ PA` -/

section SwInvolutionPA

/-- `β`-coded prefix table of `+4`-shifted `MUL4P4` `sw` on `{0, ..., x}` inside `A ⊨ PA`. -/
noncomputable def SwTableA (A : Type*) [L_arith.Structure A] (x a b : A) : Prop :=
  ∀ m : A, leA A m x →
    (ltA A m (ofNatA A 4) → betaA A a b m = m) ∧
    (leA A (ofNatA A 4) m →
      betaA A a b m =
        addA A (addA A (mulA A (ofNatA A 4)
          (pairC A (betaA A a b (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))))
                   (betaA A a b (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))))))
          (ofNatA A 4))
          (modA A (subA A m (ofNatA A 4)) (ofNatA A 4)))

section SwPA

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

private theorem pa_not_lt_of_le {x y : A} (hle : leA A x y) (hlt : ltA A y x) : False :=
  pa_lt_irrefl hPA y (pa_lt_of_lt_of_le hPA hlt hle)

private theorem pa_lt_or_ge (x y : A) : ltA A x y ∨ leA A y x := by
  rcases pa_le_total hPA x y with hxy | hyx
  · by_cases h : x = y
    · exact Or.inr (h ▸ pa_le_refl hPA x)
    · exact Or.inl ((pa_lt_iff_le_and_ne hPA).mpr ⟨hxy, h⟩)
  · exact Or.inr hyx

private theorem pa_four_ne_zero : (ofNatA A 4 : A) ≠ zeroA A := by
  intro h
  exact absurd (pa_ofNat_inj hPA (h.trans (pa_ofNat_zero (A := A)).symm)) (by decide)

private theorem pa_div4_sub4_lt_of_ge4 {m : A} (hm : leA A (ofNatA A 4) m) :
    ltA A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4)) m := by
  set m' := subA A m (ofNatA A 4)
  have hsub_lt : ltA A m' m := pa_sub_lt_self hPA hm ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 4))
  have hdm := pa_div_add_mod hPA m' (ofNatA A 4) (pa_four_ne_zero hPA)
  have hq_le : leA A (divA A m' (ofNatA A 4)) m' := by
    have h1 := pa_le_trans hPA
      (pa_le_mul_self_left hPA (ofNatA A 4) (divA A m' (ofNatA A 4)) ((pa_ofNat_lt_iff hPA).mpr
        (by decide : 0 < 4)))
      (pa_le_add_self_right _ (modA A m' (ofNatA A 4)))
    rwa [← hdm] at h1
  exact pa_lt_of_le_of_lt hPA hq_le hsub_lt

private theorem pa_sub4_add4 (p r : A) :
    subA A (addA A (addA A p (ofNatA A 4)) r) (ofNatA A 4) = addA A p r :=
  pa_sub_eq_of_add_eq hPA (by
    rw [pa_add_comm hPA (ofNatA A 4), pa_add_assoc hPA, pa_add_comm hPA r (ofNatA A 4),
      ← pa_add_assoc hPA])

private theorem pa_definable1_swTable_packed :
    FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun u => SwTableA A (cFstA A u) (cFstA A (cSndA A u)) (cSndA A (cSndA A u)))) (arguments 0)) := by
  let fx : A → A := cFstA A
  let fa : A → A := fun u => cFstA A (cSndA A u)
  let fb : A → A := fun u => cSndA A (cSndA A u)
  have hfx : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fx) (arguments 0)) := pa_definableFun1_cFst hPA
  have hfa : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fa) (arguments 0)) := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
  have hfb : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fb) (arguments 0)) := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
  have h_sub2 : FiniteDefinableFunction L_arith A (fun arguments : Fin 2 → A => (subA A) (arguments 0) (arguments 1)) := pa_definableFun2_sub hPA
  have h_mod2 : FiniteDefinableFunction L_arith A (fun arguments : Fin 2 → A => (modA A) (arguments 0) (arguments 1)) := pa_definableFun2_mod hPA
  have h_div2 : FiniteDefinableFunction L_arith A (fun arguments : Fin 2 → A => (divA A) (arguments 0) (arguments 1)) := pa_definableFun2_div hPA
  have h_beta_of {g : (Fin 2 → A) → A}
      (hg : FiniteDefinableFunction L_arith A g) :
      FiniteDefinableFunction L_arith A
        (fun xs => betaA A (fa (xs 0)) (fb (xs 0)) (g xs)) :=
    pa_definable_beta hPA (hfa.reindex ![0]) (hfb.reindex ![0]) hg
  have h_m4 : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => ((fun m => subA A m (ofNatA A 4))) (arguments 0)) :=
    (FiniteDefinableFunction.app₂ h_sub2 (FiniteDefinableFunction.proj 0) (FiniteDefinableFunction.const (ofNatA A 4)))
  have h_q1 : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => ((fun m => divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) (arguments 0)) :=
    (FiniteDefinableFunction.app₂ h_div2 h_m4 (FiniteDefinableFunction.const (ofNatA A 4)))
  have h_r : FiniteDefinableFunction L_arith A (fun arguments : Fin 2 → A => ((fun _ m => modA A (subA A m (ofNatA A 4)) (ofNatA A 4))) (arguments 0) (arguments 1)) :=
    FiniteDefinableFunction.reindex ![1] ((FiniteDefinableFunction.app₂ h_mod2 h_m4 (FiniteDefinableFunction.const (ofNatA A 4))))
  have h_sndq : FiniteDefinableFunction L_arith A (fun arguments : Fin 2 → A => ((fun _ m => sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4)))) (arguments 0) (arguments 1)) :=
    FiniteDefinableFunction.reindex ![1] ((pa_definableFun1_sndC hPA).comp h_q1)
  have h_fstq : FiniteDefinableFunction L_arith A (fun arguments : Fin 2 → A => ((fun _ m => fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4)))) (arguments 0) (arguments 1)) :=
    FiniteDefinableFunction.reindex ![1] ((pa_definableFun1_fstC hPA).comp h_q1)
  have h_bm : FiniteDefinableFunction L_arith A (fun arguments : Fin 2 → A => ((fun u m => betaA A (fa u) (fb u) m)) (arguments 0) (arguments 1)) :=
    h_beta_of (FiniteDefinableFunction.proj 1)
  have h_bs := h_beta_of h_sndq
  have h_bf := h_beta_of h_fstq
  have h_rhs : FiniteDefinableFunction L_arith A (fun arguments : Fin 2 → A => ((fun u m =>
      addA A (addA A (mulA A (ofNatA A 4)
        (pairC A (betaA A (fa u) (fb u) (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))))
                 (betaA A (fa u) (fb u) (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))))))
        (ofNatA A 4))
        (modA A (subA A m (ofNatA A 4)) (ofNatA A 4)))) (arguments 0) (arguments 1)) :=
    (FiniteDefinableFunction.app₂ definable_add ((FiniteDefinableFunction.app₂ definable_add ((FiniteDefinableFunction.app₂ definable_mul (FiniteDefinableFunction.const (ofNatA A 4)) ((FiniteDefinableFunction.app₂ (pa_definableFun2_pairC hPA) h_bs h_bf)))) (FiniteDefinableFunction.const (ofNatA A 4)))) h_r)
  have h_lt4 : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => ((fun _ m => ltA A m (ofNatA A 4))) (arguments 0) (arguments 1)) :=
    (FiniteDefinable.app₂ definable_lt (FiniteDefinableFunction.proj 1) (FiniteDefinableFunction.const (ofNatA A 4)))
  have h_ge4 : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => ((fun _ m => leA A (ofNatA A 4) m)) (arguments 0) (arguments 1)) :=
    (FiniteDefinable.app₂ definable_le (FiniteDefinableFunction.const (ofNatA A 4)) (FiniteDefinableFunction.proj 1))
  have h_le : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => ((fun u m => leA A m (fx u))) (arguments 0) (arguments 1)) :=
    (FiniteDefinable.app₂ definable_le (FiniteDefinableFunction.proj 1) (FiniteDefinableFunction.reindex ![0] hfx))
  exact FiniteDefinable.all (h_le.imp
    ((h_lt4.imp ((FiniteDefinableFunction.eq h_bm (FiniteDefinableFunction.proj 1)))).and
     (h_ge4.imp (FiniteDefinableFunction.eq h_bm h_rhs))))

theorem pa_swTable_exists (x : A) : ∃ a b : A, SwTableA A x a b := by
  have hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => (fun n => ∃ a b : A, SwTableA A n a b) (arguments 0)) :=
    pa_definable_ex_pair hPA (R := fun n a b => SwTableA A (n 0) a b) (pa_definable1_swTable_packed hPA)
  refine pa_induction hPA (P := fun n => ∃ a b : A, SwTableA A n a b) hP ?_ ?_ x
  · rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (zeroA A) with ⟨a, b, _, h0⟩
    refine ⟨a, b, fun m hm => ?_⟩
    have hm0 : m = zeroA A := pa_le_antisymm hPA hm (pa_zero_le hPA m)
    subst hm0
    refine ⟨fun _ => h0, fun hge => ?_⟩
    exact False.elim (pa_not_lt_of_le hPA hge ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 4)))
  · rintro n ⟨a, b, htab⟩
    let _ := Classical.propDecidable (ltA A (succA A n) (ofNatA A 4))
    let val : A :=
      if ltA A (succA A n) (ofNatA A 4) then succA A n
      else addA A (addA A (mulA A (ofNatA A 4)
        (pairC A (betaA A a b (sndC A (divA A (subA A (succA A n) (ofNatA A 4)) (ofNatA A 4))))
                 (betaA A a b (fstC A (divA A (subA A (succA A n) (ofNatA A 4)) (ofNatA A 4))))))
        (ofNatA A 4))
        (modA A (subA A (succA A n) (ofNatA A 4)) (ofNatA A 4))
    rcases pa_beta_extend hPA a b (succA A n) val with ⟨a', b', hagree, hs⟩
    refine ⟨a', b', fun m hm => ?_⟩
    rcases (pa_le_succ_iff_le_or_eq hPA).mp hm with hmn | rfl
    · have hmlt : ltA A m (succA A n) := by
        rcases hmn with ⟨d, hd⟩
        exact ⟨d, by rw [(basicLaws_of_model hPA).add_succ, hd]⟩
      have hm_tab := htab m hmn
      refine ⟨fun hlt4 => by rw [hagree m hmlt, hm_tab.1 hlt4], fun hge4 => ?_⟩
      have hqlt := pa_div4_sub4_lt_of_ge4 hPA hge4
      have hs_lt : ltA A (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) (succA A n) :=
        pa_lt_of_le_of_lt hPA (pa_sndC_le hPA _) (pa_lt_trans hPA hqlt hmlt)
      have hf_lt : ltA A (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) (succA A n) :=
        pa_lt_of_le_of_lt hPA (pa_fstC_le hPA _) (pa_lt_trans hPA hqlt hmlt)
      rw [hagree m hmlt, hagree _ hs_lt, hagree _ hf_lt]
      exact hm_tab.2 hge4
    · refine ⟨fun hlt4 => by rw [hs]; simp [val, hlt4], fun hge4 => ?_⟩
      have hnotlt : ¬ ltA A (succA A n) (ofNatA A 4) := pa_not_lt_of_le hPA hge4
      have hqlt := pa_div4_sub4_lt_of_ge4 hPA hge4
      have hs_lt :
        ltA A (sndC A (divA A (subA A (succA A n) (ofNatA A 4)) (ofNatA A 4))) (succA A n) :=
        pa_lt_of_le_of_lt hPA (pa_sndC_le hPA _) hqlt
      have hf_lt :
        ltA A (fstC A (divA A (subA A (succA A n) (ofNatA A 4)) (ofNatA A 4))) (succA A n) :=
        pa_lt_of_le_of_lt hPA (pa_fstC_le hPA _) hqlt
      rw [hs, hagree _ hs_lt, hagree _ hf_lt]
      simp [val, hnotlt]

theorem pa_swTable_uniq {x₁ a₁ b₁ x₂ a₂ b₂ : A}
    (h1 : SwTableA A x₁ a₁ b₁) (h2 : SwTableA A x₂ a₂ b₂) :
    ∀ m : A, leA A m x₁ → leA A m x₂ → betaA A a₁ b₁ m = betaA A a₂ b₂ m := by
  have hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => (fun m => leA A m x₁ → leA A m x₂ → betaA A a₁ b₁ m = betaA A a₂ b₂ m) (arguments 0)) :=
    ((FiniteDefinable.app₂ definable_le (FiniteDefinableFunction.proj 0) (FiniteDefinableFunction.const x₁))).imp
      (((FiniteDefinable.app₂ definable_le (FiniteDefinableFunction.proj 0) (FiniteDefinableFunction.const x₂))).imp
        ((FiniteDefinableFunction.eq (pa_definable_beta hPA (FiniteDefinableFunction.const a₁)
            (FiniteDefinableFunction.const b₁) (FiniteDefinableFunction.proj 0)) (pa_definable_beta hPA (FiniteDefinableFunction.const a₂)
            (FiniteDefinableFunction.const b₂) (FiniteDefinableFunction.proj 0)))))
  refine pa_strong_induction hPA hP ?_
  intro m ih hm1 hm2
  rcases pa_lt_or_ge hPA m (ofNatA A 4) with hlt4 | hge4
  · rw [(h1 m hm1).1 hlt4, (h2 m hm2).1 hlt4]
  · rw [(h1 m hm1).2 hge4, (h2 m hm2).2 hge4]
    have hqlt := pa_div4_sub4_lt_of_ge4 hPA hge4
    have hs_lt : ltA A (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) m :=
      pa_lt_of_le_of_lt hPA (pa_sndC_le hPA _) hqlt
    have hf_lt : ltA A (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) m :=
      pa_lt_of_le_of_lt hPA (pa_fstC_le hPA _) hqlt
    have hs_le : leA A (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) m :=
      ((pa_lt_iff_le_and_ne hPA).mp hs_lt).1
    have hf_le : leA A (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) m :=
      ((pa_lt_iff_le_and_ne hPA).mp hf_lt).1
    rw [ih _ hs_lt (pa_le_trans hPA hs_le hm1) (pa_le_trans hPA hs_le hm2),
        ih _ hf_lt (pa_le_trans hPA hf_le hm1) (pa_le_trans hPA hf_le hm2)]

/-- `PA`-internal self-inverse `+4`-shifted `MUL4P4` involution `swA : A → A`. -/
noncomputable def swA (A : Type*) [L_arith.Structure A] (hPA : A ⊨ PA) (x : A) : A :=
  let a := Classical.choose (pa_swTable_exists hPA x)
  let b := Classical.choose (Classical.choose_spec (pa_swTable_exists hPA x))
  betaA A a b x

theorem pa_swA_eq_of_table {x a b m : A} (ht : SwTableA A x a b) (hm : leA A m x) :
    swA A hPA m = betaA A a b m := by
  unfold swA
  have ht_m := Classical.choose_spec (Classical.choose_spec (pa_swTable_exists hPA m))
  exact pa_swTable_uniq hPA ht_m ht m (pa_le_refl hPA m) hm

theorem pa_swA_eq_iff (x y : A) :
    swA A hPA x = y ↔ ∃ a b : A, SwTableA A x a b ∧ betaA A a b x = y := by
  constructor
  · intro h
    rcases pa_swTable_exists hPA x with ⟨a, b, ht⟩
    exact ⟨a, b, ht, (pa_swA_eq_of_table hPA ht (pa_le_refl hPA x)).symm.trans h⟩
  · rintro ⟨a, b, ht, hb⟩
    exact (pa_swA_eq_of_table hPA ht (pa_le_refl hPA x)).trans hb

theorem pa_definableFun1_swA : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (swA A hPA) (arguments 0)) := by
  refine FiniteDefinable.equiv (fun arguments => (fun x y => pa_swA_eq_iff hPA x y) (arguments 0) (arguments 1)) ?_
  refine pa_definable_of_pair hPA ?_
  let fx : A → A := fun u => cFstA A (cFstA A u)
  let fy : A → A := fun u => cSndA A (cFstA A u)
  let fa : A → A := fun u => cFstA A (cSndA A u)
  let fb : A → A := fun u => cSndA A (cSndA A u)
  have hfx : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fx) (arguments 0)) := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cFst hPA)
  have hfy : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fy) (arguments 0)) := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cFst hPA)
  have hfa : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fa) (arguments 0)) := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
  have hfb : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fb) (arguments 0)) := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
  have htab : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun u => SwTableA A (fx u) (fa u) (fb u))) (arguments 0)) := by
    have hcomp := (pa_definable1_swTable_packed hPA).comp
      (P := fun u => SwTableA A (cFstA A u) (cFstA A (cSndA A u)) (cSndA A (cSndA A u)))
      ((FiniteDefinableFunction.app₂ (pa_definableFun2_cPair hPA) hfx ((FiniteDefinableFunction.app₂ (pa_definableFun2_cPair hPA) hfa hfb))))
    refine FiniteDefinable.equiv (fun arguments => ?_) hcomp
    let u := arguments 0
    simp [cFstA, cSndA, pa_cUnpair_cPair hPA]
  have heq : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun u => betaA A (fa u) (fb u) (fx u) = fy u)) (arguments 0)) :=
    (FiniteDefinableFunction.eq (pa_definable_beta hPA hfa hfb hfx) hfy)
  exact pa_definable_ex_pair hPA
    (R := fun p a b => SwTableA A (cFstA A (p 0)) a b ∧ betaA A a b (cFstA A (p 0)) = cSndA A (p 0))
    (htab.and heq)

theorem pa_swA_lt4 {m : A} (hm : ltA A m (ofNatA A 4)) : swA A hPA m = m := by
  rcases pa_swTable_exists hPA m with ⟨a, b, ht⟩
  rw [pa_swA_eq_of_table hPA ht (pa_le_refl hPA m), (ht m (pa_le_refl hPA m)).1 hm]

theorem pa_swA_ge4 {m : A} (hm : leA A (ofNatA A 4) m) :
    swA A hPA m =
      addA A (addA A (mulA A (ofNatA A 4)
        (pairC A (swA A hPA (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))))
                 (swA A hPA (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))))))
        (ofNatA A 4))
        (modA A (subA A m (ofNatA A 4)) (ofNatA A 4)) := by
  rcases pa_swTable_exists hPA m with ⟨a, b, ht⟩
  have hqlt := pa_div4_sub4_lt_of_ge4 hPA hm
  have hs_le : leA A (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) m :=
    ((pa_lt_iff_le_and_ne hPA).mp (pa_lt_of_le_of_lt hPA (pa_sndC_le hPA _) hqlt)).1
  have hf_le : leA A (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) m :=
    ((pa_lt_iff_le_and_ne hPA).mp (pa_lt_of_le_of_lt hPA (pa_fstC_le hPA _) hqlt)).1
  rw [pa_swA_eq_of_table hPA ht (pa_le_refl hPA m),
      pa_swA_eq_of_table hPA ht hs_le,
      pa_swA_eq_of_table hPA ht hf_le]
  exact (ht m (pa_le_refl hPA m)).2 hm

theorem pa_swA_zero : swA A hPA (zeroA A) = zeroA A :=
  pa_swA_lt4 hPA ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 4))

theorem pa_swA_one : swA A hPA (ofNatA A 1) = ofNatA A 1 :=
  pa_swA_lt4 hPA ((pa_ofNat_lt_iff hPA).mpr (by decide : 1 < 4))

theorem pa_swA_two : swA A hPA (ofNatA A 2) = ofNatA A 2 :=
  pa_swA_lt4 hPA ((pa_ofNat_lt_iff hPA).mpr (by decide : 2 < 4))

private theorem pa_div_mod_four_pair (q r : A) (hr : ltA A r (ofNatA A 4)) :
    divA A (addA A (mulA A (ofNatA A 4) q) r) (ofNatA A 4) = q ∧
    modA A (addA A (mulA A (ofNatA A 4) q) r) (ofNatA A 4) = r := by
  have hspec : divModSpec A (addA A (mulA A (ofNatA A 4) q) r) (ofNatA A 4) q r :=
    Or.inr ⟨pa_four_ne_zero hPA, rfl, hr⟩
  exact pa_divMod_of_spec hPA hspec

theorem pa_swA_invol : ∀ n : A, swA A hPA (swA A hPA n) = n := by
  have hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun n => swA A hPA (swA A hPA n) = n)) (arguments 0)) :=
    (FiniteDefinableFunction.eq ((pa_definableFun1_swA hPA).comp (pa_definableFun1_swA hPA)) (FiniteDefinableFunction.proj 0))
  refine pa_strong_induction hPA hP ?_
  intro n ih
  rcases pa_lt_or_ge hPA n (ofNatA A 4) with hlt4 | hge4
  · rw [pa_swA_lt4 hPA hlt4, pa_swA_lt4 hPA hlt4]
  · rw [pa_swA_ge4 hPA hge4]
    set m' := subA A n (ofNatA A 4)
    set q := divA A m' (ofNatA A 4)
    set r := modA A m' (ofNatA A 4)
    have hr : ltA A r (ofNatA A 4) := pa_mod_lt hPA m' (ofNatA A 4) (pa_four_ne_zero hPA)
    have hqlt : ltA A q n := pa_div4_sub4_lt_of_ge4 hPA hge4
    have hge4' : leA A (ofNatA A 4)
        (addA A (addA A (mulA A (ofNatA A 4) (pairC A (swA A hPA (sndC A q)) (swA A hPA
          (fstC A q)))) (ofNatA A 4)) r) :=
      pa_le_trans hPA (pa_le_add_self_left hPA _ _) (pa_le_add_self_right _ r)
    rw [pa_swA_ge4 hPA hge4', pa_sub4_add4 hPA]
    have hdm :=
      pa_div_mod_four_pair hPA (pairC A (swA A hPA (sndC A q)) (swA A hPA (fstC A q))) r hr
    rw [hdm.1, hdm.2, pa_sndC_pairC hPA, pa_fstC_pairC hPA]
    rw [ih (fstC A q) (pa_lt_of_le_of_lt hPA (pa_fstC_le hPA q) hqlt),
        ih (sndC A q) (pa_lt_of_le_of_lt hPA (pa_sndC_le hPA q) hqlt),
        pa_pairC_unpairC hPA q]
    have h4m' : addA A (ofNatA A 4) m' = n := by
      rcases hge4 with ⟨d, hd⟩
      have hm' : m' = d := pa_sub_eq_of_add_eq hPA hd
      rw [hm', hd]
    have hqrm : addA A (mulA A (ofNatA A 4) q) r = m' :=
      (pa_div_add_mod hPA m' (ofNatA A 4) (pa_four_ne_zero hPA)).symm
    calc addA A (addA A (mulA A (ofNatA A 4) q) (ofNatA A 4)) r
        = addA A (addA A (ofNatA A 4) (mulA A (ofNatA A 4) q)) r := by
          rw [pa_add_comm hPA (mulA A (ofNatA A 4) q) (ofNatA A 4)]
      _ = addA A (ofNatA A 4) (addA A (mulA A (ofNatA A 4) q) r) := pa_add_assoc hPA _ _ _
      _ = addA A (ofNatA A 4) m' := by rw [hqrm]
      _ = n := h4m'

theorem pa_swA_inj {x y : A} (h : swA A hPA x = swA A hPA y) : x = y := by
  have h1 := congrArg (swA A hPA) h
  rwa [pa_swA_invol hPA, pa_swA_invol hPA] at h1

private theorem pa_swA_tag (x y t : A) (ht : ltA A t (ofNatA A 4)) :
    swA A hPA (addA A (addA A (mulA A (ofNatA A 4) (pairC A x y)) (ofNatA A 4)) t) =
      addA A (addA A (mulA A (ofNatA A 4) (pairC A (swA A hPA y) (swA A hPA x))) (ofNatA A 4)) t :=
        by
  have hge4 :
    leA A (ofNatA A 4) (addA A (addA A (mulA A (ofNatA A 4) (pairC A x y)) (ofNatA A 4)) t) :=
    pa_le_trans hPA (pa_le_add_self_left hPA _ _) (pa_le_add_self_right _ t)
  rw [pa_swA_ge4 hPA hge4, pa_sub4_add4 hPA]
  have hdm := pa_div_mod_four_pair hPA (pairC A x y) t ht
  rw [hdm.1, hdm.2, pa_sndC_pairC hPA, pa_fstC_pairC hPA]

theorem pa_swA_cIA (a b : A) : swA A hPA (cIA A a b) = cISwA A (swA A hPA a) (swA A hPA b) := by
  have h := pa_swA_tag hPA a b (zeroA A) ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 4))
  simpa only [cIA, cISwA, (basicLaws_of_model hPA).add_zero] using h

theorem pa_swA_cQA (x a : A) : swA A hPA (cQA A x a) = cQSwA A (swA A hPA x) (swA A hPA a) := by
  have h := pa_swA_tag hPA a x (ofNatA A 1) ((pa_ofNat_lt_iff hPA).mpr (by decide : 1 < 4))
  simpa only [cQA, cQSwA, pa_add_assoc hPA, pa_ofNat_add hPA] using h

theorem pa_swA_cMA (a b : A) : swA A hPA (cMA A a b) = cMSwA A (swA A hPA a) (swA A hPA b) := by
  have h := pa_swA_tag hPA a b (ofNatA A 2) ((pa_ofNat_lt_iff hPA).mpr (by decide : 2 < 4))
  simpa only [cMA, cMSwA, pa_add_assoc hPA, pa_ofNat_add hPA] using h

theorem pa_swA_cEA (a b : A) : swA A hPA (cEA A a b) = cESwA A (swA A hPA a) (swA A hPA b) := by
  have h := pa_swA_tag hPA a b (ofNatA A 3) ((pa_ofNat_lt_iff hPA).mpr (by decide : 3 < 4))
  simpa only [cEA, cESwA, pa_add_assoc hPA, pa_ofNat_add hPA] using h

theorem pa_swA_cAxA16A (a d h : A) :
    swA A hPA (cAxA16A A a d h) = cAxA16SwA A (swA A hPA a) (swA A hPA d) (swA A hPA h) := by
  simp only [cAxA16A, cAxA16SwA, cFA, pa_swA_cIA hPA, pa_swA_cQA hPA, pa_swA_two hPA]

theorem pa_swA_cAxA2A (d h : A) :
    swA A hPA (cAxA2A A d h) = cAxA2SwA A (swA A hPA d) (swA A hPA h) := by
  simp only [cAxA2A, cAxA2SwA, cFA, pa_swA_cIA hPA, pa_swA_cQA hPA, pa_swA_cEA hPA, pa_swA_two hPA]

theorem pa_swA_cAxA5'A (a d h : A) :
    swA A hPA (cAxA5'A A a d h) = cAxA5'SwA A (swA A hPA a) (swA A hPA d) (swA A hPA h) := by
  simp only [cAxA5'A, cAxA5'SwA, pa_swA_cIA hPA, pa_swA_cQA hPA]

theorem pa_swA_cAxA7A (a d h u : A) :
    swA A hPA (cAxA7A A a d h u) =
      cAxA7SwA A (swA A hPA a) (swA A hPA d) (swA A hPA h) (swA A hPA u) := by
  simp only [cAxA7A, cAxA7SwA, pa_swA_cIA hPA]

theorem pa_swA_cAxGA (a d h : A) :
    swA A hPA (cAxGA A a d h) = cAxGSwA A (swA A hPA a) (swA A hPA d) (swA A hPA h) := by
  simp only [cAxGA, cAxGSwA, cVMQA, cVMQSwA, cA34QA, cA34QSwA, cCoreQA, cCoreQSwA,
    cHPA, cHPSwA, cHSA, cHSSwA, cSubQA, cSubQSwA, cHBA, cHBSwA,
    cFA, pa_swA_cIA hPA, pa_swA_cQA hPA, pa_swA_cMA hPA, pa_swA_cEA hPA, pa_swA_two hPA]

end SwPA

end SwInvolutionPA

section SwExtraPA

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_definable_cISwA {arity : Nat} {f g : (Fin arity → A) → A}
    (hf : FiniteDefinableFunction L_arith A f) (hg : FiniteDefinableFunction L_arith A g) :
    FiniteDefinableFunction L_arith A (fun x => cISwA A (f x) (g x)) := by
  unfold cISwA
  exact (FiniteDefinableFunction.app₂ definable_add ((FiniteDefinableFunction.app₂ definable_mul (FiniteDefinableFunction.const (ofNatA A 4)) ((FiniteDefinableFunction.app₂ (pa_definableFun2_pairC hPA) hg hf)))) (FiniteDefinableFunction.const (ofNatA A 4)))

theorem pa_definable_cQSwA {arity : Nat} {f g : (Fin arity → A) → A}
    (hf : FiniteDefinableFunction L_arith A f) (hg : FiniteDefinableFunction L_arith A g) :
    FiniteDefinableFunction L_arith A (fun x => cQSwA A (f x) (g x)) := by
  unfold cQSwA
  exact (FiniteDefinableFunction.app₂ definable_add ((FiniteDefinableFunction.app₂ definable_mul (FiniteDefinableFunction.const (ofNatA A 4)) ((FiniteDefinableFunction.app₂ (pa_definableFun2_pairC hPA) hf hg)))) (FiniteDefinableFunction.const (ofNatA A 5)))

theorem pa_definable_cMSwA {arity : Nat} {f g : (Fin arity → A) → A}
    (hf : FiniteDefinableFunction L_arith A f) (hg : FiniteDefinableFunction L_arith A g) :
    FiniteDefinableFunction L_arith A (fun x => cMSwA A (f x) (g x)) := by
  unfold cMSwA
  exact (FiniteDefinableFunction.app₂ definable_add ((FiniteDefinableFunction.app₂ definable_mul (FiniteDefinableFunction.const (ofNatA A 4)) ((FiniteDefinableFunction.app₂ (pa_definableFun2_pairC hPA) hg hf)))) (FiniteDefinableFunction.const (ofNatA A 6)))

theorem pa_definable_cESwA {arity : Nat} {f g : (Fin arity → A) → A}
    (hf : FiniteDefinableFunction L_arith A f) (hg : FiniteDefinableFunction L_arith A g) :
    FiniteDefinableFunction L_arith A (fun x => cESwA A (f x) (g x)) := by
  unfold cESwA
  exact (FiniteDefinableFunction.app₂ definable_add ((FiniteDefinableFunction.app₂ definable_mul (FiniteDefinableFunction.const (ofNatA A 4)) ((FiniteDefinableFunction.app₂ (pa_definableFun2_pairC hPA) hg hf)))) (FiniteDefinableFunction.const (ofNatA A 7)))

theorem pa_definable_cAxA16Sw {arity : Nat} {fa fd fh : (Fin arity → A) → A}
    (hfa : FiniteDefinableFunction L_arith A fa) (hfd : FiniteDefinableFunction L_arith A fd) (hfh : FiniteDefinableFunction L_arith A fh) :
    FiniteDefinableFunction L_arith A (fun x => cAxA16SwA A (fa x) (fd x) (fh x)) := by
  have hcF : FiniteDefinableFunction L_arith A (fun _ : Fin arity → A => cFA A) := FiniteDefinableFunction.const (cFA A)
  exact pa_definable_cISwA hPA
    (pa_definable_cQSwA hPA hfh (pa_definable_cISwA hPA (pa_definable_cISwA hPA
      (pa_definable_cQSwA hPA hfh hfa) hcF) hfd))
    (pa_definable_cISwA hPA (pa_definable_cISwA hPA (pa_definable_cQSwA hPA hfh hfd)
      hcF) hfa)

theorem pa_definable_cAxA2Sw {arity : Nat} {fd fh : (Fin arity → A) → A}
    (hfd : FiniteDefinableFunction L_arith A fd) (hfh : FiniteDefinableFunction L_arith A fh) :
    FiniteDefinableFunction L_arith A (fun x => cAxA2SwA A (fd x) (fh x)) :=
  pa_definable_cISwA hPA (pa_definable_cQSwA hPA hfh (pa_definable_cESwA hPA hfd hfh))
    (FiniteDefinableFunction.const (cFA A))

theorem pa_definable_cAxA5'Sw {arity : Nat} {fa fd fh : (Fin arity → A) → A}
    (hfa : FiniteDefinableFunction L_arith A fa) (hfd : FiniteDefinableFunction L_arith A fd) (hfh : FiniteDefinableFunction L_arith A fh) :
    FiniteDefinableFunction L_arith A (fun x => cAxA5'SwA A (fa x) (fd x) (fh x)) :=
  pa_definable_cISwA hPA
    (pa_definable_cQSwA hPA hfd (pa_definable_cQSwA hPA hfa hfh))
    (pa_definable_cQSwA hPA hfa (pa_definable_cQSwA hPA hfd hfh))

theorem pa_definable_cAxA7Sw {arity : Nat} {fa fd fh fu : (Fin arity → A) → A}
    (hfa : FiniteDefinableFunction L_arith A fa) (hfd : FiniteDefinableFunction L_arith A fd)
    (hfh : FiniteDefinableFunction L_arith A fh) (hfu : FiniteDefinableFunction L_arith A fu) :
    FiniteDefinableFunction L_arith A (fun x => cAxA7SwA A (fa x) (fd x) (fh x) (fu x)) :=
  pa_definable_cISwA hPA
    (pa_definable_cISwA hPA (pa_definable_cISwA hPA hfa hfu) hfd)
    (pa_definable_cISwA hPA (pa_definable_cISwA hPA hfd hfa)
      (pa_definable_cISwA hPA hfh hfa))

theorem pa_definable_cAxGSw {arity : Nat} {fa fd fh : (Fin arity → A) → A}
    (hfa : FiniteDefinableFunction L_arith A fa) (hfd : FiniteDefinableFunction L_arith A fd) (hfh : FiniteDefinableFunction L_arith A fh) :
    FiniteDefinableFunction L_arith A (fun x => cAxGSwA A (fa x) (fd x) (fh x)) := by
  have hcF : FiniteDefinableFunction L_arith A (fun _ : Fin arity → A => cFA A) := FiniteDefinableFunction.const (cFA A)
  have hvm := pa_definable_cISwA hPA (pa_definable_cMSwA hPA hfd hfh)
    (pa_definable_cQSwA hPA hfa (pa_definable_cMSwA hPA hfd hfh))
  have ha34 := pa_definable_cISwA hPA
    (pa_definable_cISwA hPA
      (pa_definable_cQSwA hPA hfa (pa_definable_cISwA hPA
        (pa_definable_cMSwA hPA hfa hfh) (pa_definable_cMSwA hPA hfa hfd)))
      (pa_definable_cISwA hPA
        (pa_definable_cQSwA hPA hfa (pa_definable_cISwA hPA
          (pa_definable_cMSwA hPA hfh hfa) (pa_definable_cMSwA hPA hfd hfa))) hcF))
    (pa_definable_cESwA hPA hfd hfh)
  have hhb := pa_definable_cQSwA hPA hfh
    (pa_definable_cISwA hPA hfa
      (pa_definable_cISwA hPA (pa_definable_cQSwA hPA hfh (pa_definable_cISwA hPA hfa
        (pa_definable_cMSwA hPA hfa hfh))) hcF))
  have hsub :=
    pa_definable_cQSwA hPA hfa (pa_definable_cISwA hPA (pa_definable_cMSwA hPA hfh hfa)
    (pa_definable_cMSwA hPA hfd hfa))
  have hhs := pa_definable_cQSwA hPA hfd
    (pa_definable_cISwA hPA hfa (pa_definable_cISwA hPA (pa_definable_cQSwA hPA hfd
      (pa_definable_cISwA hPA hsub hhb)) hcF))
  have hhp :=
    pa_definable_cQSwA hPA hfh (pa_definable_cISwA hPA hhs
    (pa_definable_cMSwA hPA hfa hfh))
  have hcore :=
    pa_definable_cQSwA hPA hfa (pa_definable_cISwA hPA hhb
    (pa_definable_cISwA hPA hhp hcF))
  exact pa_definable_cISwA hPA (pa_definable_cISwA hPA hvm
    (pa_definable_cISwA hPA ha34 hcore)) hcF

theorem pa_left_le_cISw (a b : A) : leA A a (cISwA A a b) :=
  pa_le_trans hPA (pa_right_le_pairC hPA b a)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ ((pa_ofNat_lt_iff hPA).mpr
      (by decide : 0 < 4)))
      (pa_le_add_self_right _ _))

theorem pa_right_le_cISw (a b : A) : leA A b (cISwA A a b) :=
  pa_le_trans hPA (pa_left_le_pairC hPA b a)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ ((pa_ofNat_lt_iff hPA).mpr
      (by decide : 0 < 4)))
      (pa_le_add_self_right _ _))

end SwExtraPA

section EnumeratorArith

section StoreEncodingPA

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_decodeMemory_encode (m : Memory A) : decodeMemory A (encodeMemory A m) = m := by
  cases m
  simp only [decodeMemory, encodeMemory, cFstA, cSndA, pa_cUnpair_cPair hPA]

theorem pa_encodeMemory_decode (z : A) : encodeMemory A (decodeMemory A z) = z := by
  simp only [encodeMemory, decodeMemory, pa_cPair_cUnpair hPA]

theorem pa_decodeEnumeratorState_encode (st : EnumeratorState A) : decodeEnumeratorState A (encodeEnumeratorState A st) = st := by
  cases st
  simp only [decodeEnumeratorState, encodeEnumeratorState, cFstA, cSndA, pa_cUnpair_cPair hPA,
    pa_decodeMemory_encode hPA]

theorem pa_encodeEnumeratorState_decode (z : A) : encodeEnumeratorState A (decodeEnumeratorState A z) = z := by
  simp only [encodeEnumeratorState, decodeEnumeratorState, pa_encodeMemory_decode hPA, pa_cPair_cUnpair hPA]

end StoreEncodingPA

section EnumStepPA

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_decodeStep_tail_le (code : A) : leA A ((decodeStep (arithmeticOperations A)) code).2 code := by
  unfold decodeStep
  dsimp only [parsedOutput, Option.map]
  split_ifs
  · exact pa_sndC_le hPA code
  · exact pa_le_trans hPA (pa_sndC_le hPA _) (pa_sndC_le hPA code)
  · exact pa_le_trans hPA (pa_sndC_le hPA _) (pa_le_trans hPA (pa_sndC_le hPA _)
      (pa_sndC_le hPA code))

theorem pa_stepWord_tail_le {E : AxiomPrefix A} {code pl' : A} {m m' : Memory A}
    (h : (stepWord (arithmeticOperations A) E) code m = some (pl', m')) : leA A pl' code := by
  unfold stepWord at h
  dsimp only [parsedOutput, Option.map] at h
  cases hd : ((decodeStep (arithmeticOperations A)) code).1 with
  | shift =>
    rw [hd] at h; dsimp only [parsedOutput, Option.map] at h
    cases hc : (stepCommand (arithmeticOperations A) E) .shift m with
    | none => rw [hc] at h; cases h
    | some _ =>
      rw [hc] at h; dsimp only [parsedOutput, Option.map] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; exact pa_decodeStep_tail_le hPA code
  | mp x =>
    rw [hd] at h; dsimp only [parsedOutput, Option.map] at h
    cases hc : (stepCommand (arithmeticOperations A) E) (.mp x) m with
    | none => rw [hc] at h; cases h
    | some _ =>
      rw [hc] at h; dsimp only [parsedOutput, Option.map] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; exact pa_decodeStep_tail_le hPA code
  | ax a x y =>
    rw [hd] at h; dsimp only [parsedOutput, Option.map] at h
    cases hc : (stepCommand (arithmeticOperations A) E) (.ax a x y) m with
    | none => rw [hc] at h; cases h
    | some _ =>
      rw [hc] at h; dsimp only [parsedOutput, Option.map] at h
      by_cases had : a = addA A m.d x
      · rw [ite_eq_left had] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact pa_le_trans hPA (pa_sndC_le hPA _) (pa_decodeStep_tail_le hPA code)
      · rw [ite_eq_right had] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩; exact pa_decodeStep_tail_le hPA code

theorem pa_decodeStep_shift (tail : A) :
    (decodeStep (arithmeticOperations A)) (wrapCommand (arithmeticOperations A) .shift tail) = (.shift, tail) := by
  unfold decodeStep wrapCommand
  simp [pa_fstC_pairC hPA, pa_sndC_pairC hPA]

theorem pa_decodeStep_mp (x tail : A) :
    (decodeStep (arithmeticOperations A)) (wrapCommand (arithmeticOperations A) (.mp x) tail) = (.mp x, tail) := by
  unfold decodeStep wrapCommand
  have h10 : ofNatA A 1 ≠ zeroA A := (basicLaws_of_model hPA).succ_ne_zero _
  simp [pa_fstC_pairC hPA, pa_sndC_pairC hPA, h10]

theorem pa_decodeStep_ax (a x y tail : A) :
    (decodeStep (arithmeticOperations A)) (wrapCommand (arithmeticOperations A) (.ax a x y) tail) = (.ax a x y, tail) := by
  unfold decodeStep wrapCommand
  have hne0 : addA A a (ofNatA A 2) ≠ zeroA A := fun h => by
    have := (pa_add_eq_zero_iff hPA).mp h
    exact (basicLaws_of_model hPA).succ_ne_zero _ this.2
  have hne1 : addA A a (ofNatA A 2) ≠ ofNatA A 1 := fun h => by
    have hge : leA A (ofNatA A 2) (addA A a (ofNatA A 2)) := pa_le_add_self_left hPA a _
    rw [h] at hge
    exact absurd ((pa_ofNat_le_iff hPA).mp hge) (by decide)
  have hsub : subA A (addA A a (ofNatA A 2)) (ofNatA A 2) = a :=
    pa_sub_eq_of_add_eq hPA (pa_add_comm hPA (ofNatA A 2) a)
  simp [pa_fstC_pairC hPA, pa_sndC_pairC hPA, hne0, hne1, hsub]

private theorem pa_definable_stepPlRel {arity : Nat} {fc fpl' fmt fmw fmd fmh fmt' fmw' fmd' fmh' : (Fin arity → A) → A}
    (hfc : FiniteDefinableFunction L_arith A fc) (hfpl' : FiniteDefinableFunction L_arith A fpl')
    (hfmt : FiniteDefinableFunction L_arith A fmt) (hfmw : FiniteDefinableFunction L_arith A fmw)
    (hfmd : FiniteDefinableFunction L_arith A fmd) (hfmh : FiniteDefinableFunction L_arith A fmh)
    (hfmt' : FiniteDefinableFunction L_arith A fmt') (hfmw' : FiniteDefinableFunction L_arith A fmw')
    (hfmd' : FiniteDefinableFunction L_arith A fmd') (hfmh' : FiniteDefinableFunction L_arith A fmh') :
    FiniteDefinable L_arith A (fun z =>
      (stepWord (arithmeticOperations A) ⟨[]⟩) (fc z) ⟨fmt z, fmw z, fmd z, fmh z⟩ =
        some (fpl' z, ⟨fmt' z, fmw' z, fmd' z, fmh' z⟩)) := by
  have htag := (pa_definableFun1_fstC hPA).comp hfc
  have hrest := (pa_definableFun1_sndC hPA).comp hfc
  have h0 : FiniteDefinable L_arith A (fun z => fstC A (fc z) = zeroA A ∧
      addA A (fmt z) (fmh z) ≠ ofNatA A 1 ∧
      fpl' z = sndC A (fc z) ∧
      fmt' z = fmh z ∧ fmw' z = sndC A (fmw z) ∧ fmd' z = fmd z ∧ fmh' z = fstC A (fmw z)) :=
    ((FiniteDefinableFunction.eq htag (FiniteDefinableFunction.const (zeroA A)))).and
      (((FiniteDefinableFunction.eq (definable_add.app₂ hfmt hfmh) (FiniteDefinableFunction.const (ofNatA A 1)))).not.and
        ((FiniteDefinableFunction.eq hfpl' hrest).and
          ((FiniteDefinableFunction.eq hfmt' hfmh).and
            (((FiniteDefinableFunction.eq hfmw' ((pa_definableFun1_sndC hPA).comp hfmw))).and
              ((FiniteDefinableFunction.eq hfmd' hfmd).and
                ((FiniteDefinableFunction.eq hfmh' ((pa_definableFun1_fstC hPA).comp hfmw))))))))
  have hv := definable_add.app₂ hfmd ((pa_definableFun1_fstC hPA).comp hrest)
  have hiv := pa_definable_cISwA hPA hfmt hv
  have hrest1 := (pa_definableFun1_sndC hPA).comp hrest
  have h1 : FiniteDefinable L_arith A (fun z => fstC A (fc z) = ofNatA A 1 ∧
      fpl' z = sndC A (sndC A (fc z)) ∧
      ((fmh z = cISwA A (fmt z) (addA A (fmd z) (fstC A (sndC A (fc z)))) ∧
        fmt' z = addA A (fmd z) (fstC A (sndC A (fc z))) ∧
        fmw' z = pairC A (zeroA A) (fmw z) ∧
        fmd' z = addA A (fmd z) (fstC A (sndC A (fc z))) ∧ fmh' z = zeroA A) ∨
       (fmh z ≠ cISwA A (fmt z) (addA A (fmd z) (fstC A (sndC A (fc z)))) ∧
        fmt' z = zeroA A ∧ fmw' z = fmw z ∧
        fmd' z = addA A (fmd z) (fstC A (sndC A (fc z))) ∧ fmh' z = zeroA A))) :=
    ((FiniteDefinableFunction.eq htag (FiniteDefinableFunction.const (ofNatA A 1)))).and
      ((FiniteDefinableFunction.eq hfpl' hrest1).and
        (((FiniteDefinableFunction.eq hfmh hiv).and
          ((FiniteDefinableFunction.eq hfmt' hv).and
            (((FiniteDefinableFunction.eq hfmw' ((pa_definableFun2_pairC hPA).app₂ (FiniteDefinableFunction.const
              (zeroA A)) hfmw))).and
              ((FiniteDefinableFunction.eq hfmd' hv).and ((FiniteDefinableFunction.eq hfmh' (FiniteDefinableFunction.const (zeroA A)))))))).or
         ((FiniteDefinableFunction.eq hfmh hiv).not.and
          (((FiniteDefinableFunction.eq hfmt' (FiniteDefinableFunction.const (zeroA A)))).and
            ((FiniteDefinableFunction.eq hfmw' hfmw).and
              ((FiniteDefinableFunction.eq hfmd' hv).and ((FiniteDefinableFunction.eq hfmh' (FiniteDefinableFunction.const (zeroA A))))))))))
  have ha := (pa_definableFun2_sub hPA).app₂ htag (FiniteDefinableFunction.const (ofNatA A 2))
  have hy := (pa_definableFun1_fstC hPA).comp hrest
  have hx := (pa_definableFun1_fstC hPA).comp hrest1
  have hrest2 := (pa_definableFun1_sndC hPA).comp hrest1
  have hd2 := definable_add.app₂ hfmd hx
  have hh2 := definable_add.app₂ hfmh hy
  have hw0 := (pa_definableFun2_pairC hPA).app₂ hfmt hfmw
  have hw1 := (pa_definableFun2_pairC hPA).app₂ (pa_definable_cQSwA hPA hfmd hfmh) hw0
  have hw2 := (pa_definableFun2_pairC hPA).app₂ (pa_definable_cAxA7Sw hPA ha hd2 hh2 hfmd) hw1
  have hw3 := (pa_definableFun2_pairC hPA).app₂ (pa_definable_cAxA2Sw hPA hd2 hh2) hw2
  have hw4 := (pa_definableFun2_pairC hPA).app₂ (pa_definable_cAxA5'Sw hPA ha hd2 hh2) hw3
  have hw5 := (pa_definableFun2_pairC hPA).app₂ (pa_definable_cAxA16Sw hPA ha hd2 hh2) hw4
  have hG := pa_definable_cAxGSw hPA ha hd2 hh2
  have h2_fall :=
    (FiniteDefinableFunction.eq ha hd2).and
      (((FiniteDefinableFunction.eq hfpl' ((pa_definableFun1_sndC hPA).comp hrest2))).and
        (((FiniteDefinableFunction.eq hfmt' (FiniteDefinableFunction.const (zeroA A)))).and
          ((FiniteDefinableFunction.eq hfmw' hw5).and
            (((FiniteDefinableFunction.eq hfmd' ((pa_definableFun1_fstC hPA).comp hrest2))).and
              ((FiniteDefinableFunction.eq hfmh' (FiniteDefinableFunction.const (zeroA A))))))))
  have h2_nofall :=
    (FiniteDefinableFunction.eq ha hd2).not.and
      ((FiniteDefinableFunction.eq hfpl' hrest2).and
        ((((FiniteDefinableFunction.eq ha hh2).not.and (FiniteDefinableFunction.eq hfmt' hG)).or
          ((FiniteDefinableFunction.eq ha hh2).and ((FiniteDefinableFunction.eq hfmt' (FiniteDefinableFunction.const (zeroA A)))))).and
          ((FiniteDefinableFunction.eq hfmw' hw5).and
            (((FiniteDefinableFunction.eq hfmd' (FiniteDefinableFunction.const (zeroA A)))).and
              ((FiniteDefinableFunction.eq hfmh' (FiniteDefinableFunction.const (zeroA A))))))))
  have h2 :=
    ((FiniteDefinableFunction.eq htag (FiniteDefinableFunction.const (zeroA A)))).not.and
      (((FiniteDefinableFunction.eq htag (FiniteDefinableFunction.const (ofNatA A 1)))).not.and
        (h2_fall.or h2_nofall))
  refine FiniteDefinable.equiv (fun z => ?_) (h0.or (h1.or h2))
  dsimp only [stepWord, decodeStep, stepCommand, shiftMemory, axOutput, parsedOutput, Option.map, List.foldr_nil]
  by_cases ht0 : fstC A (fc z) = zeroA A
  · rw [ite_eq_left ht0]
    dsimp only [parsedOutput, Option.map]
    constructor
    · intro hs
      left
      by_cases hsum : addA A (fmt z) (fmh z) = ofNatA A 1
      · rw [ite_eq_left hsum] at hs; cases hs
      · rw [ite_eq_right hsum] at hs
        have hmk := Option.some.inj hs
        have hpl := (congrArg Prod.fst hmk).symm
        have hm := congrArg Prod.snd hmk
        exact ⟨ht0, hsum, hpl, (congrArg Memory.t hm).symm, (congrArg Memory.w hm).symm,
          (congrArg Memory.d hm).symm, (congrArg Memory.h hm).symm⟩
    · rintro (⟨_, hsum, hpl, hmt, hmw, hmd, hmh⟩ | ⟨h01, _⟩ | ⟨h00, _⟩)
      · simp only [ite_eq_right hsum, hpl, hmt, hmw, hmd, hmh]
      · exact False.elim ((basicLaws_of_model hPA).succ_ne_zero _ (ht0.symm.trans h01).symm)
      · exact False.elim (h00 ht0)
  · by_cases ht1 : fstC A (fc z) = ofNatA A 1
    · rw [ite_eq_right ht0, ite_eq_left ht1]
      dsimp only [parsedOutput, Option.map]
      constructor
      · intro hs
        right; left
        split_ifs at hs with heq
        · have hmk := Option.some.inj hs
          have hpl := (congrArg Prod.fst hmk).symm
          have hm := congrArg Prod.snd hmk
          exact ⟨ht1, hpl, Or.inl ⟨heq, (congrArg Memory.t hm).symm, (congrArg Memory.w hm).symm,
            (congrArg Memory.d hm).symm, (congrArg Memory.h hm).symm⟩⟩
        · have hmk := Option.some.inj hs
          have hpl := (congrArg Prod.fst hmk).symm
          have hm := congrArg Prod.snd hmk
          exact ⟨ht1, hpl, Or.inr ⟨heq, (congrArg Memory.t hm).symm, (congrArg Memory.w hm).symm,
            (congrArg Memory.d hm).symm, (congrArg Memory.h hm).symm⟩⟩
      · rintro (⟨hz, _⟩ | ⟨_, hpl, (⟨heq, ht, hw, hd, hh⟩ | ⟨hne, ht, hw, hd, hh⟩)⟩ | ⟨_, hne1, _⟩)
        · exact False.elim (ht0 hz)
        · simp only [ite_eq_left heq, hpl, ht, hw, hd, hh]
        · simp only [ite_eq_right hne, hpl, ht, hw, hd, hh]
        · exact False.elim (hne1 ht1)
    · rw [ite_eq_right ht0, ite_eq_right ht1]
      dsimp only [parsedOutput, Option.map]
      constructor
      · intro hs
        right; right
        refine ⟨ht0, ht1, ?_⟩
        by_cases had : subA A (fstC A (fc z)) (ofNatA A 2) =
          addA A (fmd z) (fstC A (sndC A (sndC A (fc z))))
        · rw [ite_eq_left had] at hs
          have hmk := Option.some.inj hs
          have hpl := (congrArg Prod.fst hmk).symm
          have hm := congrArg Prod.snd hmk
          exact Or.inl ⟨had, hpl, (congrArg Memory.t hm).symm, (congrArg Memory.w hm).symm,
            (congrArg Memory.d hm).symm, (congrArg Memory.h hm).symm⟩
        · rw [ite_eq_right had] at hs
          have hmk := Option.some.inj hs
          have hpl := (congrArg Prod.fst hmk).symm
          have hm := congrArg Prod.snd hmk
          refine Or.inr ⟨had, hpl, ?_, (congrArg Memory.w hm).symm,
            (congrArg Memory.d hm).symm, (congrArg Memory.h hm).symm⟩
          by_cases hah : subA A (fstC A (fc z)) (ofNatA A 2) =
            addA A (fmh z) (fstC A (sndC A (fc z)))
          · right; refine ⟨hah, ?_⟩
            have ht' := (congrArg Memory.t hm).symm
            simpa [had, hah] using ht'
          · left; refine ⟨hah, ?_⟩
            have ht' := (congrArg Memory.t hm).symm
            simpa [had, hah] using ht'
      · rintro (⟨hz, _⟩ | ⟨h01, _⟩ | ⟨_, _, htr⟩)
        · exact False.elim (ht0 hz)
        · exact False.elim (ht1 h01)
        · rcases htr with ⟨had, hpl, ht, hw, hd, hh⟩ | ⟨had, hpl, hgh, hw, hd, hh⟩
          · simp only [ite_eq_left had, hpl, ht, hw, hd, hh, List.foldr_append, List.foldr_cons, List.foldr_nil]
          · rcases hgh with ⟨hah, ht⟩ | ⟨hah, ht⟩
            · simp only [ite_eq_right had, ite_eq_left (And.intro had hah), hpl, ht, hw, hd, hh, List.foldr_append, List.foldr_cons, List.foldr_nil]
            · have hnot :
                ¬ (subA A (fstC A (fc z)) (ofNatA A 2) ≠
                addA A (fmd z) (fstC A (sndC A (sndC A (fc z)))) ∧
                subA A (fstC A (fc z)) (ofNatA A 2) ≠ addA A (fmh z) (fstC A (sndC A (fc z)))) :=
                fun h => h.2 hah
              simp only [ite_eq_right had, ite_eq_right hnot, hpl, ht, hw, hd, hh, List.foldr_append, List.foldr_cons, List.foldr_nil]

theorem pa_definable_stepEnumerator_none {arity : Nat} {fst : (Fin arity → A) → A} (hfst : FiniteDefinableFunction L_arith A fst) :
    FiniteDefinable L_arith A (fun x => (stepEnumerator (arithmeticOperations A) ⟨[]⟩) (decodeEnumeratorState A (fst x)) = none) := by
  have hnp := (pa_definableFun1_cFst hPA).comp hfst
  have hpl := (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp hfst)
  have hm := (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp hfst)
  have hmt := (pa_definableFun1_cFst hPA).comp hm
  have hmh :=
    (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp hm))
  have hc0 := (pa_definableFun2_pairC hPA).app₂ (FiniteDefinableFunction.const (zeroA A)) hnp
  have hc1 := (pa_definableFun2_sub hPA).app₂ hpl (FiniteDefinableFunction.const (ofNatA A 1))
  have hnone_of : ∀ {fc : (Fin arity → A) → A}, FiniteDefinableFunction L_arith A fc →
      FiniteDefinable L_arith A (fun x =>
        fstC A (fc x) = zeroA A ∧
        addA A (decodeMemory A (cSndA A (cSndA A (fst x)))).t
          (decodeMemory A (cSndA A (cSndA A (fst x)))).h = ofNatA A 1) := by
    intro fc hfc
    exact ((FiniteDefinableFunction.eq ((pa_definableFun1_fstC hPA).comp hfc) (FiniteDefinableFunction.const (zeroA A)))).and
      ((FiniteDefinableFunction.eq (definable_add.app₂ hmt hmh) (FiniteDefinableFunction.const (ofNatA A 1))))
  have hdef :=
    (((FiniteDefinableFunction.eq hpl (FiniteDefinableFunction.const (zeroA A)))).and (hnone_of hc0)).or
    (((FiniteDefinableFunction.eq hpl (FiniteDefinableFunction.const (zeroA A)))).not.and (hnone_of hc1))
  refine FiniteDefinable.equiv (fun x => ?_) hdef
  unfold stepEnumerator decodeEnumeratorState
  set mx := decodeMemory A (cSndA A (cSndA A (fst x)))
  by_cases hpl0 : cFstA A (cSndA A (fst x)) = zeroA A
  · constructor
    · intro h
      dsimp only [parsedOutput, Option.map] at h; rw [ite_eq_left hpl0] at h
      left
      cases hcmd : (stepWord (arithmeticOperations A) ⟨[]⟩) (pairC A (zeroA A) (cFstA A (fst x))) mx with
      | none => exact ⟨hpl0, (stepWord_none_iff (arithmeticOperations A) ⟨[]⟩ _ mx).mp hcmd⟩
      | some res => rcases res with ⟨_, _⟩; rw [hcmd] at h; cases h
    · rintro (⟨_, hc⟩ | ⟨hne, _⟩)
      · dsimp only [parsedOutput, Option.map]; simp only [hpl0, ↓reduceIte, (stepWord_none_iff (arithmeticOperations A) ⟨[]⟩ _ mx).mpr hc]
      · exact False.elim (hne hpl0)
  · constructor
    · intro h
      dsimp only [parsedOutput, Option.map] at h; rw [ite_eq_right hpl0] at h
      right
      cases hcmd : (stepWord (arithmeticOperations A) ⟨[]⟩) (subA A (cFstA A (cSndA A (fst x))) (ofNatA A 1)) mx with
      | none => exact ⟨hpl0, (stepWord_none_iff (arithmeticOperations A) ⟨[]⟩ _ mx).mp hcmd⟩
      | some res => rcases res with ⟨_, _⟩; rw [hcmd] at h; cases h
    · rintro (⟨h0, _⟩ | ⟨_, hc⟩)
      · exact False.elim (hpl0 h0)
      · dsimp only [parsedOutput, Option.map]; simp only [hpl0, ↓reduceIte, (stepWord_none_iff (arithmeticOperations A) ⟨[]⟩ _ mx).mpr hc]

/-! ### Coded Command-Tail Execution & Concatenation -/

/-- One step of executing a coded command tail `tail : A` on memory `m : Memory A`. -/
theorem pa_tailStep_empty_definable : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => ((OpenTuring.Calculus.CGB2.BeforeAX.Internal.TailStepCode (A := A) ⟨[]⟩)) (arguments 0) (arguments 1)) := by
  refine pa_definable_of_pair hPA ?_
  have hz := pa_definableFun1_cFst hPA
  have hz' := pa_definableFun1_cSnd hPA
  have ht₁ := (pa_definableFun1_cFst hPA).comp hz
  have hm₁ := (pa_definableFun1_cSnd hPA).comp hz
  have ht₂ := (pa_definableFun1_cFst hPA).comp hz'
  have hm₂ := (pa_definableFun1_cSnd hPA).comp hz'
  have hw := (pa_definableFun2_sub hPA).app₂ ht₁ (FiniteDefinableFunction.const (ofNatA A 1))
  have hmt₁ := (pa_definableFun1_cFst hPA).comp hm₁
  have hmw₁ := (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp hm₁)
  have hmd₁ :=
    (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp hm₁))
  have hmh₁ :=
    (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp hm₁))
  have hmt₂ := (pa_definableFun1_cFst hPA).comp hm₂
  have hmw₂ := (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp hm₂)
  have hmd₂ :=
    (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp hm₂))
  have hmh₂ :=
    (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp hm₂))
  have hdef := ((FiniteDefinableFunction.eq ht₁ (FiniteDefinableFunction.const (zeroA A)))).not.and
    (pa_definable_stepPlRel hPA hw ht₂ hmt₁ hmw₁ hmd₁ hmh₁ hmt₂ hmw₂ hmd₂ hmh₂)
  refine FiniteDefinable.equiv (fun arguments => ?_) hdef
  let x := arguments 0
  show (OpenTuring.Calculus.CGB2.BeforeAX.Internal.TailStepCode (A := A) ⟨[]⟩) (cFstA A x) (cSndA A x) ↔ _
  unfold OpenTuring.Calculus.CGB2.BeforeAX.Internal.TailStepCode
  constructor
  · rintro ⟨w, ht1eq, hcmd⟩
    have hw_sub : subA A (cFstA A (cFstA A x)) (ofNatA A 1) = w := by
      rw [ht1eq]; exact pa_sub_succ_one hPA w
    refine ⟨by rw [ht1eq]; exact (basicLaws_of_model hPA).succ_ne_zero w, ?_⟩
    rw [hw_sub]; exact hcmd
  · rintro ⟨hne, hcmd⟩
    rcases pa_cases hPA (cFstA A (cFstA A x)) with h0 | ⟨w, hw⟩
    · exact False.elim (hne h0)
    · have hw_sub : subA A (cFstA A (cFstA A x)) (ofNatA A 1) = w := by
        rw [hw]; exact pa_sub_succ_one hPA w
      refine ⟨w, hw, ?_⟩
      rwa [← hw_sub]

/-! ### Proof Compiler Helpers, `cWord*` Gadgets & `cEnumHaltsA_of_cInconsistentA` -/

theorem pa_decodeStep_wrapCommand (cmd : Command A) (tail : A) :
    (decodeStep (arithmeticOperations A)) ((wrapCommand (arithmeticOperations A)) cmd tail) = (cmd, tail) := by
  cases cmd with
  | shift => exact pa_decodeStep_shift hPA tail
  | mp x => exact pa_decodeStep_mp hPA x tail
  | ax a x y => exact pa_decodeStep_ax hPA a x y tail

private theorem pa_zero_lt_succ (k : A) : ltA A (zeroA A) (succA A k) :=
  ⟨k, pa_zero_add hPA (succA A k)⟩

omit hPA in

open Classical in

/-! ### Explicit `cWord*` Gadgets & Compilation of `CProofA` -/

open Classical in
noncomputable def IsStackExt (A : Type*) [L_arith.Structure A] (k W' W : A) : Prop :=
  ∃ c d : A, betaA A c d (zeroA A) = W' ∧
    (∀ m : A, ltA A m k → betaA A c d (succA A m) = sndC A (betaA A c d m)) ∧
    betaA A c d k = W

/-- Stack extension remains definable after substitution of functions of any finite arity. -/
theorem pa_definable_isStackExt {arity : Nat}
    {fk fW' fW : (Fin arity → A) → A}
    (hfk : FiniteDefinableFunction L_arith A fk)
    (hfW' : FiniteDefinableFunction L_arith A fW')
    (hfW : FiniteDefinableFunction L_arith A fW) :
    FiniteDefinable L_arith A (fun xs => IsStackExt A (fk xs) (fW' xs) (fW xs)) := by
  let input : Fin arity → Fin (arity + 2) := Fin.castAdd 2
  let c : Fin (arity + 2) := (0 : Fin 2).natAdd arity
  let d : Fin (arity + 2) := (1 : Fin 2).natAdd arity
  have hc : FiniteDefinableFunction L_arith A (fun xs => xs c) := .proj c
  have hd : FiniteDefinableFunction L_arith A (fun xs => xs d) := .proj d
  have hk := hfk.reindex input
  have hb0 := pa_definable_beta hPA hc hd (.const (zeroA A))
  have hbk := pa_definable_beta hPA hc hd hk
  have hindex : FiniteDefinableFunction L_arith A
      (fun ys : Fin (arity + 2 + 1) → A => ys (Fin.last (arity + 2))) := .proj _
  have hbi := pa_definable_beta hPA (hc.reindex Fin.castSucc)
    (hd.reindex Fin.castSucc) hindex
  have hbsi := pa_definable_beta hPA (hc.reindex Fin.castSucc)
    (hd.reindex Fin.castSucc) (definable_succ.comp hindex)
  have hsteps : FiniteDefinable L_arith A (fun xs : Fin (arity + 2) → A =>
      ∀ m, ltA A m (fk (xs ∘ input)) →
        betaA A (xs c) (xs d) (succA A m) = sndC A (betaA A (xs c) (xs d) m)) :=
    FiniteDefinable.all
      ((definable_lt.app₂ hindex (hk.reindex Fin.castSucc)).imp
        (hbsi.eq ((pa_definableFun1_sndC hPA).comp hbi)))
  have hbody := (hb0.eq (hfW'.reindex input)).and
    (hsteps.and (hbk.eq (hfW.reindex input)))
  refine FiniteDefinable.equiv (fun xs => ?_) (hbody.exists_tuple 2)
  simp only [Function.comp_def, input, c, d, Fin.append_left, Fin.append_right]
  constructor
  · rintro ⟨c, d, h⟩
    exact ⟨![c, d], h⟩
  · rintro ⟨ys, h⟩
    exact ⟨ys 0, ys 1, h⟩

theorem pa_isStackExt_zero (W : A) : IsStackExt A (zeroA A) W W := by
  rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) W with ⟨c, d, _, h0⟩
  exact ⟨c, d, h0, fun m hm => False.elim (pa_not_lt_zero hPA m hm), h0⟩

theorem pa_isStackExt_cons {k W' W : A} (x : A) (h : IsStackExt A k W' W) :
    IsStackExt A (succA A k) (pairC A x W') W := by
  rcases h with ⟨c, d, h0, hstep, hk⟩
  have hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun m => ∃ c' d' : A,
      betaA A c' d' (zeroA A) = pairC A x W' ∧
      ∀ i : A, leA A i m → betaA A c' d' (succA A i) = betaA A c d i)) (arguments 0)) := by
    have hb : FiniteDefinableFunction L_arith A (fun xs : Fin 1 → A => betaA A c d (xs 0)) :=
      pa_definable_beta hPA (FiniteDefinableFunction.const c) (FiniteDefinableFunction.const d) (FiniteDefinableFunction.proj 0)
    have hc' := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hd' := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have hb0 := pa_definable_beta hPA hc' hd' (FiniteDefinableFunction.const (zeroA A))
    have hbs := pa_definable_beta hPA (n := 2) (hc'.reindex ![0]) (hd'.reindex ![0]) (definable_succ.reindex ![1])
    exact pa_definable_ex_pair hPA
      (R := fun m c' d' => betaA A c' d' (zeroA A) = pairC A x W' ∧
        ∀ i : A, leA A i (m 0) → betaA A c' d' (succA A i) = betaA A c d i)
      (((FiniteDefinableFunction.eq hb0 (FiniteDefinableFunction.const (pairC A x W')))).and
        (FiniteDefinable.all (((FiniteDefinable.app₂ definable_le (FiniteDefinableFunction.proj 1) (FiniteDefinableFunction.reindex ![0] (pa_definableFun1_cFst hPA)))).imp
          ((FiniteDefinableFunction.eq hbs (FiniteDefinableFunction.reindex ![1] hb))))))
  have hex : ∀ m : A, ∃ c' d' : A,
      betaA A c' d' (zeroA A) = pairC A x W' ∧
      ∀ i : A, leA A i m → betaA A c' d' (succA A i) = betaA A c d i := by
    refine pa_induction hPA (P := fun m => ∃ c' d' : A,
      betaA A c' d' (zeroA A) = pairC A x W' ∧
      ∀ i : A, leA A i m → betaA A c' d' (succA A i) = betaA A c d i) hP ?_ ?_
    · rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (pairC A x W') with ⟨c0, d0, _, hc0⟩
      rcases pa_beta_extend hPA c0 d0 (ofNatA A 1) (betaA A c d (zeroA A)) with ⟨c', d', hagree, h1⟩
      refine ⟨c', d', (hagree (zeroA A) ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 1))).trans hc0,
        fun i hi => ?_⟩
      rw [pa_le_antisymm hPA hi (pa_zero_le hPA i)]
      exact h1
    · rintro m ⟨c', d', hc'0, hc'i⟩
      rcases pa_beta_extend hPA c' d' (succA A (succA A m)) (betaA A c d (succA A m)) with
        ⟨c'', d'', hagree, hs⟩
      refine ⟨c'', d'', (hagree (zeroA A) (pa_zero_lt_succ hPA _)).trans hc'0, fun i hi => ?_⟩
      rcases (pa_le_succ_iff_le_or_eq hPA).mp hi with him | rfl
      · have hilt : ltA A (succA A i) (succA A (succA A m)) := by
          rcases him with ⟨u, hu⟩
          exact ⟨u, by rw [← hu, pa_succ_add hPA, (basicLaws_of_model hPA).add_succ]⟩
        rw [hagree _ hilt, hc'i i him]
      · exact hs
  rcases hex k with ⟨c', d', hc'0, hc'i⟩
  refine ⟨c', d', hc'0, fun m hm => ?_, ?_⟩
  · rcases pa_cases hPA m with rfl | ⟨m', rfl⟩
    · rw [hc'i (zeroA A) (pa_zero_le hPA k), hc'0, h0, pa_sndC_pairC hPA]
    · have hm'_lt : ltA A m' k := by
        rcases hm with ⟨u, hu⟩
        rw [pa_succ_add hPA] at hu
        exact ⟨u, (basicLaws_of_model hPA).succ_inj hu⟩
      have hm'_le : leA A m' k := ((pa_lt_iff_le_and_ne hPA).mp hm'_lt).1
      have hsm'_le : leA A (succA A m') k := (pa_lt_succ_iff_le hPA).mp hm
      rw [hc'i (succA A m') hsm'_le, hc'i m' hm'_le, hstep m' hm'_lt]
  · rw [hc'i k (pa_le_refl hPA k), hk]







end EnumStepPA

end EnumeratorArith

end OpenTuring.Arithmetic.Model
