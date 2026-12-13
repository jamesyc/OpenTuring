/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Named.HilbertQuantifiers

/-! Compile named natural deduction into Hilbert derivations. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Named

open OpenTuring.Encoding.Pairing

/-- Pure-membership equality with canonical bound variable `max x y + 1`. -/
def cEqM (x y : Nat) : Nat := cEqMu (max x y + 1) x y

/-- Diagonal-safe membership `x ∈ y` with canonical bound variables. -/
def cMem (a b : Nat) : Nat := cMemW (max a b + 1) (max a b + 2) a b

/-- Compile any `FOFormula` to a pure-`{M'}` code (Tag 3 never emitted). -/
def toCGB2 : FOFormula → Nat
  | .bot => cF
  | .eq x y => cEqM x y
  | .mem x y => cMem x y
  | .imp φ ψ => cI (toCGB2 φ) (toCGB2 ψ)
  | .all x φ => cQ x (toCGB2 φ)

theorem cPureMem_toCGB2 : ∀ φ : FOFormula, cPureMem (toCGB2 φ) = true
  | .bot => cPureMem_cF
  | .eq x y => cPureMem_cEqMu _ x y
  | .mem x y => cPureMem_cMemW _ _ x y
  | .imp φ ψ =>
    by simp only [toCGB2, cPureMem_cI, cPureMem_toCGB2 φ, cPureMem_toCGB2 ψ, Bool.and_self]
  | .all x φ => by simp only [toCGB2, cPureMem_cQ, cPureMem_toCGB2 φ]

theorem lt_of_cUsesVar {v : Nat} : ∀ c : Nat, cUsesVar v c = true → v < c := by
  refine code_rec ?_ ?_ ?_ ?_ ?_
  · intro c hc h; rw [cUsesVar_lt4 v hc] at h; cases h
  · intro a b iha ihb h
    rw [cUsesVar_cI, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Nat.lt_trans (iha h) (left_lt_cI a b)
    · exact Nat.lt_trans (ihb h) (right_lt_cI a b)
  · intro x a iha h
    rw [cUsesVar_cQ, Bool.or_eq_true, natEq_eq_true] at h
    rcases h with rfl | h
    · exact right_lt_cQ v a
    · exact Nat.lt_trans (iha h) (body_lt_cQ x a)
  · intro a b h
    rw [cUsesVar_cM, Bool.or_eq_true, natEq_eq_true, natEq_eq_true] at h
    rcases h with rfl | rfl
    · exact left_lt_cM v b
    · exact right_lt_cM a v
  · intro a b h
    rw [cUsesVar_cE, Bool.or_eq_true, natEq_eq_true, natEq_eq_true] at h
    rcases h with rfl | rfl
    · exact left_lt_cE v b
    · exact right_lt_cE a v

theorem cUsesVar_toCGB2 :
    ∀ {v : Nat} (φ : FOFormula), φ.usesVar v = true → cUsesVar v (toCGB2 φ) = true
  | v, .bot, h => Bool.noConfusion h
  | v, .eq x y, h => by
    simp only [FOFormula.usesVar, Bool.or_eq_true] at h
    simp only [toCGB2, cEqM, cUsesVar_cEqMu]
    rcases h with h | h <;> simp [h]
  | v, .mem x y, h => by
    simp only [FOFormula.usesVar, Bool.or_eq_true] at h
    simp only [toCGB2, cMem, cMemW, cUsesVar_cI, cUsesVar_cQ, cUsesVar_cM, cUsesVar_cEqMu,
      cUsesVar_cF]
    rcases h with h | h <;> simp [h]
  | v, .imp φ ψ, h => by
    simp only [FOFormula.usesVar, Bool.or_eq_true] at h
    simp only [toCGB2, cUsesVar_cI, Bool.or_eq_true]
    rcases h with h | h
    · exact Or.inl (cUsesVar_toCGB2 φ h)
    · exact Or.inr (cUsesVar_toCGB2 ψ h)
  | v, .all x φ, h => by
    simp only [FOFormula.usesVar, Bool.or_eq_true] at h
    simp only [toCGB2, cUsesVar_cQ, Bool.or_eq_true]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (cUsesVar_toCGB2 φ h)

theorem lt_toCGB2_of_usesVar {v : Nat} (φ : FOFormula) (h : φ.usesVar v = true) : v < toCGB2 φ :=
  lt_of_cUsesVar _ (cUsesVar_toCGB2 φ h)

/-! ### Renaming the canonical bound variables -/

theorem t_eqM_to_u (x y U : Nat) (hUx : U ≠ x) (hUy : U ≠ y) :
    CGB2Proof (cI (cEqM x y) (cEqMu U x y)) :=
  t_eqm_rename (max x y + 1) U x y (by omega) (by omega) hUx hUy

theorem t_u_to_eqM (x y U : Nat) (hUx : U ≠ x) (hUy : U ≠ y) :
    CGB2Proof (cI (cEqMu U x y) (cEqM x y)) :=
  t_eqm_rename U (max x y + 1) x y hUx hUy (by omega) (by omega)

theorem t_mem_to_W (a b W U : Nat) (hWU : W ≠ U) (hWa : W ≠ a) (hWb : W ≠ b) (hUa : U ≠
    a) (hUb : U ≠ b) :
    CGB2Proof (cI (cMem a b) (cMemW W U a b)) :=
  t_memW_rename _ _ W U a b (by omega) hWU (by omega) (by omega) (by omega)
    (by omega) hWa hWb hUa hUb

theorem t_W_to_mem (a b W U : Nat) (hWU : W ≠ U) (hWa : W ≠ a) (hWb : W ≠ b) (hUa : U ≠
    a) (hUb : U ≠ b) :
    CGB2Proof (cI (cMemW W U a b) (cMem a b)) :=
  t_memW_rename W U _ _ a b hWU (by omega) hWa hWb hUa hUb (by omega) (by omega) (by omega)
    (by omega)

/-! ### Vacuous quantification for every compiled `FOFormula` -/

theorem gb2_vacQuant_form (v : Nat) :
    ∀ φ : FOFormula, φ.usesVar v = false → CGB2Proof (cI (toCGB2 φ) (cQ v (toCGB2 φ)))
  | .bot, _ => gb2_cExFalso (cQ v cF)
  | .eq a b, hv => by
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at hv
    let U := max (max a b) v + 1
    have h1 := t_eqM_to_u a b U (by omega) (by omega)
    have h2 := gb2_cVacQuant v (cEqMu U a b) (cPureMem_cEqMu U a b)
      (cUsesVar_cEqMu_false (by omega) hv.1 hv.2)
    exact gb2_cComp h1 (gb2_cComp h2 (gb2_cRM v _ _ (t_u_to_eqM a b U (by omega) (by omega))))
  | .mem a b, hv => by
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at hv
    let S := max (max a b) v + 1
    have h1 := t_mem_to_W a b S (S + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h2 := gb2_cVacQuant v (cMemW S (S + 1) a b) (cPureMem_cMemW _ _ a b)
      (cUsesVar_cMemW_false (by omega) (by omega) hv.1 hv.2)
    exact gb2_cComp h1 (gb2_cComp h2 (gb2_cRM v _ _
      (t_W_to_mem a b S (S + 1) (by omega) (by omega) (by omega) (by omega) (by omega))))
  | .imp φ ψ, hv => by
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff] at hv
    exact gb2_cImp_vacQuant v (toCGB2 φ) (toCGB2 ψ) (gb2_vacQuant_form v φ hv.1)
      (gb2_vacQuant_form v ψ hv.2)
  | .all x φ, hv => by
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff] at hv
    exact gb2_cComp (gb2_cRM x _ _ (gb2_vacQuant_form v φ hv.2)) (CGB2Proof.axA5' v x (toCGB2 φ))

theorem gb2_vacQuant_neg_form (v : Nat) (φ : FOFormula) (hv : φ.usesVar v = false) :
    CGB2Proof (cI (cI (toCGB2 φ) cF) (cQ v (cI (toCGB2 φ) cF))) :=
  gb2_cImp_vacQuant v (toCGB2 φ) cF (gb2_vacQuant_form v φ hv) (gb2_cExFalso (cQ v cF))

/-! ### Bidirectional Leibniz substitution through `cEqMu u y x` -/

theorem gb2_cImp_leibniz {e a₁ a₂ b₁ b₂ : Nat}
    (ha1 : CGB2Proof (cI e (cI a₁ a₂))) (ha2 : CGB2Proof (cI e (cI a₂ a₁)))
    (hb1 : CGB2Proof (cI e (cI b₁ b₂))) (hb2 : CGB2Proof (cI e (cI b₂ b₁))) :
    CGB2Proof (cI e (cI (cI a₁ b₁) (cI a₂ b₂))) ∧ CGB2Proof (cI e (cI (cI a₂ b₂) (cI a₁ b₁))) := by
  constructor
  · refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    have ha : cGB2ProvL [a₂, cI a₁ b₁, e] a₁ :=
      cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof ha2)
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (cGB2ProvL_head _ _)
    have hb : cGB2ProvL [a₂, cI a₁ b₁, e] b₁ :=
      cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))) ha
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hb1)
      (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) hb
  · refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    have ha : cGB2ProvL [a₁, cI a₂ b₂, e] a₂ :=
      cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof ha1)
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (cGB2ProvL_head _ _)
    have hb : cGB2ProvL [a₁, cI a₂ b₂, e] b₂ :=
      cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))) ha
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hb2)
      (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) hb

/-- From `y ≡_u x`, derive `a ≡_U a[x:=y]` and `a[x:=y] ≡_U a`. -/
private theorem t_eq_hyp (x y u U a : Nat) (hux : u ≠ x) (huy : u ≠ y) (hUx : U ≠ x) (hUy : U ≠ y)
    (_hUa : U ≠ a) :
    CGB2Proof (cI (cEqMu u y x) (cEqMu U a (if a = x then y else a))) ∧
    CGB2Proof (cI (cEqMu u y x) (cEqMu U (if a = x then y else a) a)) := by
  if hax : a = x then
    subst hax
    rw [ite_eq_left rfl]
    exact ⟨gb2_cComp (t_eqm_symm u y a) (t_eqm_rename u U a y hux huy hUx hUy),
      t_eqm_rename u U y a huy hux hUy hUx⟩
  else
    rw [ite_eq_right hax]
    exact ⟨CGB2Proof.mp (gb2_cK _ _) (t_eqm_refl U a), CGB2Proof.mp (gb2_cK _ _) (t_eqm_refl U a)⟩

private theorem ite_ne_of {a x y U : Nat} (hUa : U ≠ a) (hUy : U ≠ y) :
    U ≠ (if a = x then y else a) := by
  split <;> assumption

private theorem gb2_mem_leibniz (x y u a b : Nat) (hux : u ≠ x) (huy : u ≠ y) :
    CGB2Proof (cI (cEqMu u y x) (cI (cMem a b) (cMem (if a = x then y else a) (if b =
      x then y else b)))) ∧
    CGB2Proof (cI (cEqMu u y x) (cI (cMem (if a = x then y else a) (if b =
      x then y else b)) (cMem a b))) := by
  let a' := if a = x then y else a
  let b' := if b = x then y else b
  let S := max (max (max a b) (max x y)) u + 1
  let W := S
  let U := S + 1
  have hWa' : W ≠ a' := ite_ne_of (by omega) (by omega)
  have hWb' : W ≠ b' := ite_ne_of (by omega) (by omega)
  have hUa' : U ≠ a' := ite_ne_of (by omega) (by omega)
  have hUb' : U ≠ b' := ite_ne_of (by omega) (by omega)
  rcases t_eq_hyp x y u U a hux huy (by omega) (by omega) (by omega) with ⟨ea1, ea2⟩
  rcases t_eq_hyp x y u U b hux huy (by omega) (by omega) (by omega) with ⟨eb1, eb2⟩
  have r1 := t_mem_to_W a b W U (by omega) (by omega) (by omega) (by omega) (by omega)
  have r2 := t_W_to_mem a' b' W U (by omega) hWa' hWb' hUa' hUb'
  have r3 := t_mem_to_W a' b' W U (by omega) hWa' hWb' hUa' hUb'
  have r4 := t_W_to_mem a b W U (by omega) (by omega) (by omega) (by omega) (by omega)
  have cs1 := t_memW_cong_s W U a a' b (by omega) (by omega) hWa'
  have ct1 := t_memW_cong_t W U b b' a' (by omega) (by omega) hWb' (by omega) hUb'
  have cs2 := t_memW_cong_s W U a' a b' (by omega) hWa' (by omega)
  have ct2 := t_memW_cong_t W U b' b a (by omega) hWb' (by omega) hUb' (by omega)
  constructor
  · refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    have he := cGB2ProvL_mem (L := [cMem a b, cEqMu u y x]) (List.Mem.tail _ (List.Mem.head _))
    have m1 := cGB2ProvL_mp (cGB2ProvL_of_proof r1) (cGB2ProvL_head (cMem a b) [cEqMu u y x])
    have m2 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof cs1)
      (cGB2ProvL_mp (cGB2ProvL_of_proof ea1) he)) m1
    have m3 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof ct1)
      (cGB2ProvL_mp (cGB2ProvL_of_proof eb1) he)) m2
    exact cGB2ProvL_mp (cGB2ProvL_of_proof r2) m3
  · refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    have he := cGB2ProvL_mem (L := [cMem a' b', cEqMu u y x]) (List.Mem.tail _ (List.Mem.head _))
    have m1 := cGB2ProvL_mp (cGB2ProvL_of_proof r3) (cGB2ProvL_head (cMem a' b') [cEqMu u y x])
    have m2 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof cs2)
      (cGB2ProvL_mp (cGB2ProvL_of_proof ea2) he)) m1
    have m3 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof ct2)
      (cGB2ProvL_mp (cGB2ProvL_of_proof eb2) he)) m2
    exact cGB2ProvL_mp (cGB2ProvL_of_proof r4) m3

private theorem gb2_eq_leibniz (x y u a b : Nat) (hux : u ≠ x) (huy : u ≠ y) :
    CGB2Proof (cI (cEqMu u y x) (cI (cEqM a b) (cEqM (if a = x then y else a) (if b =
      x then y else b)))) ∧
    CGB2Proof (cI (cEqMu u y x) (cI (cEqM (if a = x then y else a) (if b =
      x then y else b)) (cEqM a b))) := by
  let a' := if a = x then y else a
  let b' := if b = x then y else b
  let U := max (max (max a b) (max x y)) u + 1
  have hUa' : U ≠ a' := ite_ne_of (by omega) (by omega)
  have hUb' : U ≠ b' := ite_ne_of (by omega) (by omega)
  rcases t_eq_hyp x y u U a hux huy (by omega) (by omega) (by omega) with ⟨ea1, ea2⟩
  rcases t_eq_hyp x y u U b hux huy (by omega) (by omega) (by omega) with ⟨eb1, eb2⟩
  constructor
  · refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    have he := cGB2ProvL_mem (L := [cEqM a b, cEqMu u y x]) (List.Mem.tail _ (List.Mem.head _))
    have hab :=
      cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqM_to_u a b U (by omega) (by omega))) (cGB2ProvL_head
      (cEqM a b) [cEqMu u y x])
    have h1 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_trans U a' a b))
      (cGB2ProvL_mp (cGB2ProvL_of_proof ea2) he)) hab
    have h2 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_trans U a' b b')) h1)
      (cGB2ProvL_mp (cGB2ProvL_of_proof eb1) he)
    exact cGB2ProvL_mp (cGB2ProvL_of_proof (t_u_to_eqM a' b' U hUa' hUb')) h2
  · refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    have he := cGB2ProvL_mem (L := [cEqM a' b', cEqMu u y x]) (List.Mem.tail _ (List.Mem.head _))
    have hab :=
      cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqM_to_u a' b' U hUa' hUb')) (cGB2ProvL_head (cEqM a' b')
      [cEqMu u y x])
    have h1 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_trans U a a' b'))
      (cGB2ProvL_mp (cGB2ProvL_of_proof ea1) he)) hab
    have h2 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_trans U a b' b)) h1)
      (cGB2ProvL_mp (cGB2ProvL_of_proof eb2) he)
    exact cGB2ProvL_mp (cGB2ProvL_of_proof (t_u_to_eqM a b U (by omega) (by omega))) h2

/-- Bidirectional Leibniz substitution `y ≡_u x → (φ ↔ φ[x:=y])` for every `FOFormula`. -/
theorem gb2_leibniz_form (x y u : Nat) (hux : u ≠ x) (huy : u ≠ y) :
    ∀ φ : FOFormula, φ.hasBound x = false → φ.hasBound y = false → φ.usesVar u = false →
      CGB2Proof (cI (cEqMu u y x) (cI (toCGB2 φ) (toCGB2 (φ.subst x y)))) ∧
      CGB2Proof (cI (cEqMu u y x) (cI (toCGB2 (φ.subst x y)) (toCGB2 φ)))
  | .bot, _, _, _ =>
    ⟨CGB2Proof.mp (gb2_cK _ _) (gb2_cId cF), CGB2Proof.mp (gb2_cK _ _) (gb2_cId cF)⟩
  | .mem a b, _, _, _ => gb2_mem_leibniz x y u a b hux huy
  | .eq a b, _, _, _ => gb2_eq_leibniz x y u a b hux huy
  | .imp φ ψ, hbx, hby, hu => by
    simp only [FOFormula.hasBound, FOFormula.usesVar, Bool.or_eq_false_iff] at hbx hby hu
    rcases gb2_leibniz_form x y u hux huy φ hbx.1 hby.1 hu.1 with ⟨ha1, ha2⟩
    rcases gb2_leibniz_form x y u hux huy ψ hbx.2 hby.2 hu.2 with ⟨hb1, hb2⟩
    exact gb2_cImp_leibniz ha1 ha2 hb1 hb2
  | .all z φ, hbx, hby, hu => by
    simp only [FOFormula.hasBound, FOFormula.usesVar, Bool.or_eq_false_iff,
      natEq_eq_false] at hbx hby hu
    simp only [FOFormula.subst, ite_eq_right (Ne.symm hbx.1), toCGB2]
    rcases gb2_leibniz_form x y u hux huy φ hbx.2 hby.2 hu.2 with ⟨ha1, ha2⟩
    have hve : CGB2Proof (cI (cEqMu u y x) (cQ z (cEqMu u y x))) :=
      gb2_cVacQuant z _ (cPureMem_cEqMu u y x)
        (cUsesVar_cEqMu_false (Ne.symm hu.1) (Ne.symm hby.1) (Ne.symm hbx.1))
    constructor
    · have h1 := cGB2ProvL_gen_list z (cGB2ProvL_imp_elim (@cGB2ProvL_imp_elim [] _ _ ha1))
      refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
      exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof h1) (cGB2ProvL_head _ _))
        (cGB2ProvL_mp (cGB2ProvL_of_proof hve) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))))
    · have h1 := cGB2ProvL_gen_list z (cGB2ProvL_imp_elim (@cGB2ProvL_imp_elim [] _ _ ha2))
      refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
      exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof h1) (cGB2ProvL_head _ _))
        (cGB2ProvL_mp (cGB2ProvL_of_proof hve) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))))

/-- Universal instantiation `∀x.φ → φ[x:=y]` for every `FOFormula`. -/
theorem gb2_allElim_form (x y : Nat) (φ : FOFormula)
    (hbx : φ.hasBound x = false) (hby : φ.hasBound y = false) :
    CGB2Proof (cI (cQ x (toCGB2 φ)) (toCGB2 (φ.subst x y))) := by
  if hxy : x = y then
    subst hxy
    rw [FOFormula.subst_self]
    exact gb2_cT x _ (cPureMem_toCGB2 φ)
  else
    let u := max (max x y) φ.freshVar + 1
    have hu : φ.usesVar u = false := FOFormula.usesVar_of_ge_freshVar φ (by omega)
    have hleib := (gb2_leibniz_form x y u (by omega) (by omega) φ hbx hby hu).1
    exact t_ui_eq x y u (u + 1) _ _ hxy (by omega) (by omega) (by omega) (by omega) (by omega)
      (gb2_vacQuant_neg_form x (φ.subst x y) (FOFormula.usesVar_subst_self hxy φ hbx)) hleib

/-! ### Equality rules for `cEqM` / `cMem` -/

theorem gb2_cEqM_refl (x : Nat) : CGB2Proof (cEqM x x) := t_eqm_refl _ x

theorem gb2_cEqM_trans (x y z : Nat) : CGB2Proof (cI (cEqM x y) (cI (cEqM x z) (cEqM y z))) := by
  let U := max x (max y z) + 1
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  have hxy := cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqM_to_u x y U (by omega) (by omega)))
    (cGB2ProvL_mem (L := [cEqM x z, cEqM x y]) (List.Mem.tail _ (List.Mem.head _)))
  have hxz :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqM_to_u x z U (by omega) (by omega))) (cGB2ProvL_head
    (cEqM x z) [cEqM x y])
  have hyx := cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_symm U x y)) hxy
  have hyz := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_trans U y x z)) hyx) hxz
  exact cGB2ProvL_mp (cGB2ProvL_of_proof (t_u_to_eqM y z U (by omega) (by omega))) hyz

theorem gb2_cEqM_memL (x y z : Nat) : CGB2Proof (cI (cEqM x y) (cI (cMem x z) (cMem y z))) := by
  let S := max x (max y z) + 1
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  have he := cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqM_to_u x y (S + 1) (by omega) (by omega)))
    (cGB2ProvL_mem (L := [cMem x z, cEqM x y]) (List.Mem.tail _ (List.Mem.head _)))
  have hm :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (t_mem_to_W x z S (S + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega))) (cGB2ProvL_head (cMem x z) [cEqM x y])
  have hm2 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof
    (t_memW_cong_s S (S + 1) x y z (by omega) (by omega) (by omega))) he) hm
  exact cGB2ProvL_mp (cGB2ProvL_of_proof (t_W_to_mem y z S (S + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega))) hm2

theorem gb2_cEqM_memR (x y z : Nat) : CGB2Proof (cI (cEqM x y) (cI (cMem z x) (cMem z y))) := by
  let S := max x (max y z) + 1
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  have he := cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqM_to_u x y (S + 1) (by omega) (by omega)))
    (cGB2ProvL_mem (L := [cMem z x, cEqM x y]) (List.Mem.tail _ (List.Mem.head _)))
  have hm :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (t_mem_to_W z x S (S + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega))) (cGB2ProvL_head (cMem z x) [cEqM x y])
  have hm2 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof
    (t_memW_cong_t S (S + 1) x y z (by omega) (by omega) (by omega) (by omega) (by omega))) he) hm
  exact cGB2ProvL_mp (cGB2ProvL_of_proof (t_W_to_mem z y S (S + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega))) hm2

/-! ### Constructive `ND → CGB2Proof` Compiler (`nd_to_cgb2`) -/

/-! ### `FOFormula`-Level Hull Axiom Schema (`CGB2Ax`) -/

def foHullB (φ : FOFormula) (c d : Nat) : FOFormula :=
  .all d (.imp φ (.not (.all d (.imp φ (.not (.mem d c))))))

def foSub (c d h : Nat) : FOFormula :=
  .all c (.imp (.mem c h) (.mem c d))

def foHullS (φ : FOFormula) (c d h : Nat) : FOFormula :=
  .all h (.imp (foSub c d h) (foHullB φ c d))

def foHullP (φ : FOFormula) (c d h : Nat) : FOFormula :=
  .all d (.imp (.all h (.imp (foHullS φ c d h) (.not φ))) (.not (.mem d c)))

/-- Raw `FOFormula` axiom of the calculus: the `G_B2` hull existence. -/
inductive CGB2Ax : FOFormula → Prop where
  | hullRaw (φ : FOFormula) (d h : Nat) (had : toCGB2 φ ≠ d) (hah : toCGB2 φ ≠ h) :
      CGB2Ax (.ex (toCGB2 φ) (.and (foHullP φ (toCGB2 φ) d h) (foHullB φ (toCGB2 φ) d)))

private theorem t_mt_mem (p q : Nat) (hpq : p ≠ q) :
    CGB2Proof (cI (cMt p q) (cMem p q)) ∧ CGB2Proof (cI (cMem p q) (cMt p q)) := by
  let S := max p q + 1
  refine ⟨gb2_cComp (t_mt_to_memW S (S +
    1) p q hpq (by omega) (by omega) (by omega) (by omega) (by omega))
    (t_W_to_mem p q S (S + 1) (by omega) (by omega) (by omega) (by omega) (by omega)), ?_⟩
  exact gb2_cComp (t_mem_to_W p q S (S + 1) (by omega) (by omega) (by omega) (by omega) (by omega))
    (t_memW_to_mt S (S + 1) p q hpq (by omega) (by omega) (by omega) (by omega) (by omega))

theorem cgb2Ax_sound : ∀ ψ, CGB2Ax ψ → CGB2Proof (toCGB2 ψ)
  | _, .hullRaw φ d h had hah => by
    let a := toCGB2 φ
    have hda : d ≠ a := Ne.symm had
    have hB : CGB2Proof (cI (tB a a d) (toCGB2 (foHullB φ a d))) := by
      refine gb2_cRM d _ _ (gb2_cImpCongr (gb2_cId a) (gb2_cNegCongr ?_))
      exact gb2_cRM d _ _ (gb2_cImpCongr (gb2_cId a) (gb2_cNegCongr (t_mt_mem d a hda).1))
    have hSub : CGB2Proof (cI (toCGB2 (foSub a d h)) (tSub a d h)) :=
      gb2_cRM a _ _ (gb2_cImpCongr (t_mt_mem a h hah).1 (t_mt_mem a d had).2)
    have hS : CGB2Proof (cI (tS a a d h) (toCGB2 (foHullS φ a d h))) :=
      gb2_cRM h _ _ (gb2_cImpCongr hSub hB)
    have hP : CGB2Proof (cI (tP a a d h) (toCGB2 (foHullP φ a d h))) :=
      gb2_cRM d _ _ (gb2_cImpCongr (gb2_cRM h _ _ (gb2_cImpCongr hS (gb2_cId _)))
        (gb2_cNegCongr (t_mt_mem d a hda).2))
    have hcore : CGB2Proof (cI (cQ a (cI (cI (cI (toCGB2 (foHullP φ a d h))
        (cI (toCGB2 (foHullB φ a d)) cF)) cF) cF)) (tCore a a d h)) := by
      refine gb2_cRM a _ _ (gb2_cComp (gb2_cDne _) ?_)
      exact gb2_cImpCongr hP (gb2_cNegCongr hB)
    exact gb2_cNegCongr hcore |> fun h1 => CGB2Proof.mp h1 (t_GB2 a d h had hah)

/-- Ergonomic `G_B2` hull axiom inside `ND CGB2Ax` for ANY `φ` (which may freely use `d` and `h`,
including `d = h`!) and any fresh `c` (`φ.usesVar c = false`, `c ≠ d`, `c ≠ h`)! -/
theorem nd_gb2_hull {Γ : List FOFormula} (φ : FOFormula) (c d h : Nat)
    (hφc : φ.usesVar c = false) (hcd : c ≠ d) (hch : c ≠ h) :
    ND CGB2Ax Γ (.ex c (.and (foHullP φ c d h) (foHullB φ c d))) := by
  let φ₁ : FOFormula := .imp (.imp (.mem d h) (.mem d h)) φ
  let a := toCGB2 φ₁
  have ha_gt_d : d < a := lt_toCGB2_of_usesVar φ₁ (by simp [φ₁, FOFormula.usesVar, natEq_self])
  have ha_gt_h : h < a := lt_toCGB2_of_usesVar φ₁ (by simp [φ₁, FOFormula.usesVar, natEq_self])
  have had : a ≠ d := by omega
  have hah : a ≠ h := by omega
  let s := max (max a (max c d)) (max h φ.freshVar) + 1
  have hraw : ND CGB2Ax [] (.ex a (.and (foHullP φ₁ a d h) (foHullB φ₁ a d))) :=
    .ax (.hullRaw φ₁ d h had hah)
  have hφ_iff : ND CGB2Ax [] (.iff φ₁ φ) :=
    ND.iffI (.impI (.impE ND.hyp0 (ND.id (.mem d h)))) (.impI (.impI ND.hyp1))
  have ha_not_φ : φ.usesVar a = false := by
    cases hu : φ.usesVar a
    · rfl
    · have hlt := lt_toCGB2_of_usesVar φ hu
      have hle : toCGB2 φ ≤ a := right_le_cI _ _
      omega
  -- Step 1: Replace `φ₁` with `φ`, and rename inner bound `a → s` in `foSub` so `a` is not bound in
  -- body!
  have hB_iff : ND CGB2Ax [] (.iff (foHullB φ₁ a d) (foHullB φ a d)) :=
    ND.allCongr_nil (ND.impCongr hφ_iff (ND.notCongr (ND.allCongr_nil
      (ND.impCongr hφ_iff (ND.iffRefl _)))))
  have hSub_a_s : ND CGB2Ax [] (.iff (foSub a d h) (foSub s d h)) := by
    have hren := ND.alphaRename_nil (Ax := CGB2Ax) (x := a) (y := s)
      (φ := .imp (.mem a h) (.mem a d)) rfl (by
        simp [FOFormula.usesVar, natEq_false_of_ne (show s ≠ a by omega),
          natEq_false_of_ne (show s ≠ h by omega), natEq_false_of_ne (show s ≠ d by omega)])
    simpa [foSub, FOFormula.subst, ite_eq_right (Ne.symm hah),
      ite_eq_right (Ne.symm had)] using hren
  let S_mid (x : Nat) : FOFormula := .all h (.imp (foSub s d h) (foHullB φ x d))
  let P_mid (x : Nat) : FOFormula :=
    .all d (.imp (.all h (.imp (S_mid x) (.not φ))) (.not (.mem d x)))
  have hS1 : ND CGB2Ax [] (.iff (foHullS φ₁ a d h) (S_mid a)) :=
    ND.allCongr_nil (ND.impCongr hSub_a_s hB_iff)
  have hP1 : ND CGB2Ax [] (.iff (foHullP φ₁ a d h) (P_mid a)) :=
    ND.allCongr_nil (ND.impCongr (ND.allCongr_nil (ND.impCongr hS1 (ND.notCongr hφ_iff)))
      (ND.iffRefl _))
  have hAnd1 :
    ND CGB2Ax [] (.iff (.and (foHullP φ₁ a d h) (foHullB φ₁ a d)) (.and (P_mid a)
    (foHullB φ a d))) :=
    ND.notCongr (ND.impCongr hP1 (ND.notCongr hB_iff))
  have hex_mid_a : ND CGB2Ax [] (.ex a (.and (P_mid a) (foHullB φ a d))) :=
    .impE (ND.iffEL (ND.notCongr (ND.allCongr_nil (ND.notCongr hAnd1)))) hraw
  -- Step 2: Rename outer `∃ a` to `∃ c`!
  have hsubst_body : (FOFormula.and (P_mid a) (foHullB φ a d)).subst a c =
      FOFormula.and (P_mid c) (foHullB φ c d) := by
    simp only [FOFormula.and, FOFormula.not, P_mid, S_mid, foHullB, foSub, FOFormula.subst,
      ite_eq_right (Ne.symm had), ite_eq_right (Ne.symm hah), ite_eq_right (show s ≠ a by omega),
      ↓reduceIte, FOFormula.subst_noop φ ha_not_φ]
  have hba : (FOFormula.not (FOFormula.and (P_mid a) (foHullB φ a d))).hasBound a = false := by
    simp [FOFormula.not, P_mid, S_mid, foHullB, foSub, FOFormula.hasBound,
      natEq_false_of_ne had, natEq_false_of_ne hah, natEq_false_of_ne (show a ≠ s by omega),
      FOFormula.hasBound_eq_false_of_usesVar ha_not_φ]
  have hex_mid_c : ND CGB2Ax [] (.ex c (.and (P_mid c) (foHullB φ c d))) := by
    if hac : a = c then
      subst hac; exact hex_mid_a
    else
      have huc' : (FOFormula.not (FOFormula.and (P_mid a) (foHullB φ a d))).usesVar c = false := by
        simp [FOFormula.not, P_mid, S_mid, foHullB, foSub, FOFormula.usesVar,
          natEq_false_of_ne hcd, natEq_false_of_ne hch,
          natEq_false_of_ne (show c ≠ s by omega), natEq_false_of_ne (Ne.symm hac), hφc]
      have hren := ND.alphaRename_nil (Ax := CGB2Ax) hba huc'
      have hstep : ND CGB2Ax [] (.ex c ((FOFormula.and (P_mid a) (foHullB φ a d)).subst a c)) :=
        .impE (ND.iffEL (ND.notCongr hren)) hex_mid_a
      rwa [hsubst_body] at hstep
  -- Step 3: Rename inner `s → c` in `foSub`!
  have hSub_s_c : ND CGB2Ax [] (.iff (foSub s d h) (foSub c d h)) := by
    have hren := ND.alphaRename_nil (Ax := CGB2Ax) (x := s) (y := c)
      (φ := .imp (.mem s h) (.mem s d)) rfl (by
        simp [FOFormula.usesVar, natEq_false_of_ne (show c ≠ s by omega),
          natEq_false_of_ne hch, natEq_false_of_ne hcd])
    simpa [foSub, FOFormula.subst, ite_eq_right (show h ≠ s by omega),
      ite_eq_right (show d ≠ s by omega)] using hren
  have hS_full : ND CGB2Ax [] (.iff (S_mid c) (foHullS φ c d h)) :=
    ND.allCongr_nil (ND.impCongr hSub_s_c (ND.iffRefl _))
  have hP_full : ND CGB2Ax [] (.iff (P_mid c) (foHullP φ c d h)) :=
    ND.allCongr_nil (ND.impCongr (ND.allCongr_nil (ND.impCongr hS_full (ND.iffRefl _)))
      (ND.iffRefl _))
  have hFinal :
    ND CGB2Ax [] (.iff (.and (P_mid c) (foHullB φ c d)) (.and (foHullP φ c d h) (foHullB φ c d))) :=
    ND.notCongr (ND.impCongr hP_full (ND.iffRefl _))
  exact ND.weakenNil (.impE (ND.iffEL (ND.notCongr (ND.allCongr_nil (ND.notCongr hFinal))))
    hex_mid_c)


theorem four_le_cI (a b : Nat) : 4 ≤ cI a b := by unfold cI; omega

theorem four_le_cQ (x a : Nat) : 4 ≤ cQ x a := by unfold cQ; omega

theorem four_le_cM (a b : Nat) : 4 ≤ cM a b := by unfold cM; omega

theorem four_le_cE (a b : Nat) : 4 ≤ cE a b := by unfold cE; omega

theorem cI_ne_cF (a b : Nat) : cI a b ≠ cF := by unfold cI; show _ ≠ 2; omega

theorem cQ_ne_cF (x a : Nat) : cQ x a ≠ cF := by unfold cQ; show _ ≠ 2; omega

theorem cM_ne_cF (a b : Nat) : cM a b ≠ cF := by unfold cM; show _ ≠ 2; omega

theorem cE_ne_cF (a b : Nat) : cE a b ≠ cF := by unfold cE; show _ ≠ 2; omega

def cBoundIn (v : Nat) (c : Nat) : Bool :=
  if _hc : c < 4 then false
  else
    match (c - 4) % 4 with
    | 0 => cBoundIn v (Cantor.unpair ((c - 4) / 4)).1 || cBoundIn v (Cantor.unpair ((c - 4) / 4)).2
    | 1 => natEq v (Cantor.unpair ((c - 4) / 4)).2 || cBoundIn v (Cantor.unpair ((c - 4) / 4)).1
    | _ => false
termination_by c
decreasing_by
  all_goals
    first
    | exact cUnpair_dec_fst_lt (by assumption)
    | exact cUnpair_dec_snd_lt (by assumption)

def cSubst (x y : Nat) (c : Nat) : Nat :=
  if _hc : c < 4 then c
  else
    match (c - 4) % 4 with
    | 0 => cI (cSubst x y (Cantor.unpair ((c - 4) / 4)).1) (cSubst x y (Cantor.unpair ((c - 4) / 4)).2)
    | 1 => if (Cantor.unpair ((c - 4) / 4)).2 = x then c
        else cQ (Cantor.unpair ((c - 4) / 4)).2 (cSubst x y (Cantor.unpair ((c - 4) / 4)).1)
    | 2 => cM (if (Cantor.unpair ((c - 4) / 4)).1 = x then y else (Cantor.unpair ((c - 4) / 4)).1)
        (if (Cantor.unpair ((c - 4) / 4)).2 = x then y else (Cantor.unpair ((c - 4) / 4)).2)
    | _ => cE (if (Cantor.unpair ((c - 4) / 4)).1 = x then y else (Cantor.unpair ((c - 4) / 4)).1)
        (if (Cantor.unpair ((c - 4) / 4)).2 = x then y else (Cantor.unpair ((c - 4) / 4)).2)
termination_by c
decreasing_by
  all_goals
    first
    | exact cUnpair_dec_fst_lt (by assumption)
    | exact cUnpair_dec_snd_lt (by assumption)

theorem cBoundIn_lt4 (v : Nat) {c : Nat} (hc : c < 4) : cBoundIn v c = false := by
  rw [cBoundIn, dite_eq_left hc]

theorem cBoundIn_cI (v a b : Nat) : cBoundIn v (cI a b) = (cBoundIn v a || cBoundIn v b) := by
  rw [cBoundIn, dite_eq_right (not_lt4_cI a b)]
  simp [(dec_cI a b).1, (dec_cI a b).2]

theorem cBoundIn_cQ (v x a : Nat) : cBoundIn v (cQ x a) = (natEq v x || cBoundIn v a) := by
  rw [cBoundIn, dite_eq_right (not_lt4_cQ x a)]
  simp [(dec_cQ x a).1, (dec_cQ x a).2]

theorem cBoundIn_cM (v a b : Nat) : cBoundIn v (cM a b) = false := by
  rw [cBoundIn, dite_eq_right (not_lt4_cM a b)]
  simp [(dec_cM a b).2]

theorem cBoundIn_cE (v a b : Nat) : cBoundIn v (cE a b) = false := by
  rw [cBoundIn, dite_eq_right (not_lt4_cE a b)]
  simp [(dec_cE a b).2]

theorem cBoundIn_cF (v : Nat) : cBoundIn v cF = false := cBoundIn_lt4 v (by decide)

theorem cSubst_lt4 (x y : Nat) {c : Nat} (hc : c < 4) : cSubst x y c = c := by
  rw [cSubst, dite_eq_left hc]

theorem cSubst_cI (x y a b : Nat) : cSubst x y (cI a b) = cI (cSubst x y a) (cSubst x y b) := by
  rw [cSubst, dite_eq_right (not_lt4_cI a b)]
  simp [(dec_cI a b).1, (dec_cI a b).2]

theorem cSubst_cQ (x y z a : Nat) :
    cSubst x y (cQ z a) = if z = x then cQ z a else cQ z (cSubst x y a) := by
  rw [cSubst, dite_eq_right (not_lt4_cQ z a)]
  simp [(dec_cQ z a).1, (dec_cQ z a).2]

theorem cSubst_cM (x y a b : Nat) :
    cSubst x y (cM a b) = cM (if a = x then y else a) (if b = x then y else b) := by
  rw [cSubst, dite_eq_right (not_lt4_cM a b)]
  simp [(dec_cM a b).1, (dec_cM a b).2]

theorem cSubst_cE (x y a b : Nat) :
    cSubst x y (cE a b) = cE (if a = x then y else a) (if b = x then y else b) := by
  rw [cSubst, dite_eq_right (not_lt4_cE a b)]
  simp [(dec_cE a b).1, (dec_cE a b).2]

theorem cSubst_cF (x y : Nat) : cSubst x y cF = cF := cSubst_lt4 x y (by decide)

theorem cBoundIn_eq_false_of_usesVar {v c : Nat} (h : cUsesVar v c = false) :
    cBoundIn v c = false := by
  revert h
  refine code_rec (P := fun c => cUsesVar v c = false → cBoundIn v c = false) ?_ ?_ ?_ ?_ ?_ c
  · intro c hc _; exact cBoundIn_lt4 v hc
  · intro a b iha ihb h
    rw [cUsesVar_cI, Bool.or_eq_false_iff] at h
    rw [cBoundIn_cI, iha h.1, ihb h.2]; rfl
  · intro x a iha h
    rw [cUsesVar_cQ, Bool.or_eq_false_iff] at h
    rw [cBoundIn_cQ, h.1, iha h.2]; rfl
  · intro a b _; exact cBoundIn_cM v a b
  · intro a b _; exact cBoundIn_cE v a b

theorem cPureMem_cSubst (x y : Nat) : ∀ c :
    Nat, cPureMem c = true → cPureMem (cSubst x y c) = true := by
  refine code_rec ?_ ?_ ?_ ?_ ?_
  · intro c hc hp; rw [cSubst_lt4 x y hc]; exact hp
  · intro a b iha ihb hp
    rw [cPureMem_cI, Bool.and_eq_true] at hp
    rw [cSubst_cI, cPureMem_cI, iha hp.1, ihb hp.2]; rfl
  · intro z a iha hp
    rw [cPureMem_cQ] at hp
    rw [cSubst_cQ]
    if hzx : z = x then
      rw [ite_eq_left hzx, cPureMem_cQ]; exact hp
    else
      rw [ite_eq_right hzx, cPureMem_cQ]; exact iha hp
  · intro a b _; rw [cSubst_cM]; exact cPureMem_cM _ _
  · intro a b hp; rw [cPureMem_cE] at hp; cases hp

theorem cBoundIn_cSubst (v x y : Nat) : ∀ c : Nat, cBoundIn v (cSubst x y c) = cBoundIn v c := by
  refine code_rec ?_ ?_ ?_ ?_ ?_
  · intro c hc; rw [cSubst_lt4 x y hc]
  · intro a b iha ihb; rw [cSubst_cI, cBoundIn_cI, cBoundIn_cI, iha, ihb]
  · intro z a iha
    rw [cSubst_cQ]
    if hzx : z = x then rw [ite_eq_left hzx]
    else rw [ite_eq_right hzx, cBoundIn_cQ, cBoundIn_cQ, iha]
  · intro a b; rw [cSubst_cM, cBoundIn_cM, cBoundIn_cM]
  · intro a b; rw [cSubst_cE, cBoundIn_cE, cBoundIn_cE]

private theorem ite_var_ne {a x y : Nat} (hxy : x ≠ y) : (if a = x then y else a) ≠ x := by
  if h : a = x then rw [ite_eq_left h]; exact Ne.symm hxy
  else rw [ite_eq_right h]; exact h

theorem cUsesVar_cSubst_self {x y : Nat} (hxy : x ≠ y) :
    ∀ c : Nat, cBoundIn x c = false → cUsesVar x (cSubst x y c) = false := by
  refine code_rec ?_ ?_ ?_ ?_ ?_
  · intro c hc _; rw [cSubst_lt4 x y hc]; exact cUsesVar_lt4 x hc
  · intro a b iha ihb hb
    rw [cBoundIn_cI, Bool.or_eq_false_iff] at hb
    rw [cSubst_cI, cUsesVar_cI, iha hb.1, ihb hb.2]; rfl
  · intro z a iha hb
    rw [cBoundIn_cQ, Bool.or_eq_false_iff, natEq_eq_false] at hb
    rw [cSubst_cQ, ite_eq_right (Ne.symm hb.1), cUsesVar_cQ, natEq_false_of_ne hb.1, iha hb.2]; rfl
  · intro a b _
    rw [cSubst_cM, cUsesVar_cM, natEq_false_of_ne (Ne.symm (ite_var_ne hxy)),
      natEq_false_of_ne (Ne.symm (ite_var_ne hxy))]; rfl
  · intro a b _
    rw [cSubst_cE, cUsesVar_cE, natEq_false_of_ne (Ne.symm (ite_var_ne hxy)),
      natEq_false_of_ne (Ne.symm (ite_var_ne hxy))]; rfl

private theorem ite_self (a x : Nat) : (if a = x then x else a) = a := by
  if h : a = x then rw [ite_eq_left h, h] else rw [ite_eq_right h]

theorem cSubst_self (x : Nat) : ∀ c : Nat, cSubst x x c = c := by
  refine code_rec ?_ ?_ ?_ ?_ ?_
  · intro c hc; exact cSubst_lt4 x x hc
  · intro a b iha ihb; rw [cSubst_cI, iha, ihb]
  · intro z a iha
    rw [cSubst_cQ]
    if hzx : z = x then rw [ite_eq_left hzx] else rw [ite_eq_right hzx, iha]
  · intro a b; rw [cSubst_cM, ite_self, ite_self]
  · intro a b; rw [cSubst_cE, ite_self, ite_self]

theorem cSubst_noop {x y : Nat} : ∀ c : Nat, cUsesVar x c = false → cSubst x y c = c := by
  refine code_rec ?_ ?_ ?_ ?_ ?_
  · intro c hc _; exact cSubst_lt4 x y hc
  · intro a b iha ihb h
    rw [cUsesVar_cI, Bool.or_eq_false_iff] at h
    rw [cSubst_cI, iha h.1, ihb h.2]
  · intro z a iha h
    rw [cUsesVar_cQ, Bool.or_eq_false_iff, natEq_eq_false] at h
    rw [cSubst_cQ, ite_eq_right (Ne.symm h.1), iha h.2]
  · intro a b h
    rw [cUsesVar_cM, Bool.or_eq_false_iff, natEq_eq_false, natEq_eq_false] at h
    rw [cSubst_cM, ite_eq_right (Ne.symm h.1), ite_eq_right (Ne.symm h.2)]
  · intro a b h
    rw [cUsesVar_cE, Bool.or_eq_false_iff, natEq_eq_false, natEq_eq_false] at h
    rw [cSubst_cE, ite_eq_right (Ne.symm h.1), ite_eq_right (Ne.symm h.2)]

private theorem ite_cancel {a x z : Nat} (h : a ≠ z) :
    (if (if a = x then z else a) = z then x else if a = x then z else a) = a := by
  if h1 : a = x then rw [ite_eq_left h1, ite_eq_left rfl, h1]
  else rw [ite_eq_right h1, ite_eq_right h]

theorem cSubst_cSubst_cancel {x z : Nat} :
    ∀ c : Nat, cUsesVar z c = false → cSubst z x (cSubst x z c) = c := by
  refine code_rec ?_ ?_ ?_ ?_ ?_
  · intro c hc _; rw [cSubst_lt4 x z hc, cSubst_lt4 z x hc]
  · intro a b iha ihb h
    rw [cUsesVar_cI, Bool.or_eq_false_iff] at h
    rw [cSubst_cI, cSubst_cI, iha h.1, ihb h.2]
  · intro w a iha h
    rw [cUsesVar_cQ, Bool.or_eq_false_iff, natEq_eq_false] at h
    rw [cSubst_cQ]
    if hwx : w = x then
      rw [ite_eq_left hwx]
      have huse : cUsesVar z (cQ w a) = false := by
        rw [cUsesVar_cQ, natEq_false_of_ne h.1, h.2]; rfl
      exact cSubst_noop _ huse
    else
      rw [ite_eq_right hwx, cSubst_cQ, ite_eq_right (Ne.symm h.1), iha h.2]
  · intro a b h
    rw [cUsesVar_cM, Bool.or_eq_false_iff, natEq_eq_false, natEq_eq_false] at h
    rw [cSubst_cM, cSubst_cM, ite_cancel (Ne.symm h.1), ite_cancel (Ne.symm h.2)]
  · intro a b h
    rw [cUsesVar_cE, Bool.or_eq_false_iff, natEq_eq_false, natEq_eq_false] at h
    rw [cSubst_cE, cSubst_cE, ite_cancel (Ne.symm h.1), ite_cancel (Ne.symm h.2)]

theorem cgb2Inconsistent_of_cF (h : CGB2Proof cF) : CGB2Inconsistent :=
  CGB2Proof.mp (gb2_cExFalso 1) h

theorem cGB2ProvL_mono {L₁ L₂ : List Nat} {φ : Nat} (hsub : ∀ x ∈ L₁, x ∈ L₂) (h : cGB2ProvL L₁ φ) :
    cGB2ProvL L₂ φ := by
  induction L₁ generalizing φ with
  | nil => exact cGB2ProvL_of_proof h
  | cons a L₁ ih =>
    have h1 : cGB2ProvL L₂ (cI a φ) :=
      ih (fun x hx => hsub x (List.Mem.tail a hx)) (cGB2ProvL_imp_intro h)
    exact cGB2ProvL_mp h1 (cGB2ProvL_mem (hsub a (List.Mem.head _)))

theorem gb2_cAnd_intro2 (a b : Nat) : CGB2Proof (cI a (cI b (cAnd a b))) :=
  @cGB2ProvL_imp_intro [] a _ (cGB2ProvL_imp_intro (gb2_cAnd_intro
    (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))) (cGB2ProvL_head b [a])))

theorem nd_to_cgb2 {Ax : FOFormula → Prop}
    (hAx : ∀ φ, Ax φ → CGB2Proof (toCGB2 φ))
    {Γ : List FOFormula} {φ : FOFormula} (d : ND Ax Γ φ) :
    cGB2ProvL (Γ.map toCGB2) (toCGB2 φ) := by
  induction d with
  | ax ha => exact cGB2ProvL_of_proof (hAx _ ha)
  | hyp hm => exact cGB2ProvL_mem (List.mem_map.mpr ⟨_, hm, rfl⟩)
  | weaken hsub _ ih =>
    exact cGB2ProvL_mono (fun x hx => by
      rcases List.mem_map.mp hx with ⟨ψ, hψ, rfl⟩
      exact List.mem_map.mpr ⟨ψ, hsub ψ hψ, rfl⟩) ih
  | impI _ ih => exact cGB2ProvL_imp_intro ih
  | impE _ _ ih1 ih2 => exact cGB2ProvL_mp ih1 ih2
  | efq => exact cGB2ProvL_of_proof (gb2_cExFalso _)
  | dne => exact cGB2ProvL_of_proof (gb2_cDne _)
  | @allI Γ x φ hfr _ ih =>
    have hgen : cGB2ProvL ((Γ.map toCGB2).map (cQ x)) (cQ x (toCGB2 φ)) := cGB2ProvL_gen_list x ih
    have hvac : ∀ c ∈ Γ.map toCGB2, CGB2Proof (cI c (cQ x c)) := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨ψ, hψ, rfl⟩
      exact gb2_vacQuant_form x ψ (hfr ψ hψ)
    exact cGB2ProvL_discharge x _ _ hvac hgen
  | @allE Γ x y φ hbx hby _ ih =>
    exact cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_allElim_form x y φ hbx hby)) ih
  | @allDist Γ x φ ψ =>
    exact cGB2ProvL_of_proof (CGB2Proof.mp (gb2_cSwap (cQ x (toCGB2 φ))
      (cQ x (cI (toCGB2 φ) (toCGB2 ψ))) (cQ x (toCGB2 ψ))) (gb2_cAxA1 (toCGB2 φ) x (toCGB2 ψ)))
  | eqRefl x => exact cGB2ProvL_of_proof (gb2_cEqM_refl x)
  | eqTrans x y z => exact cGB2ProvL_of_proof (gb2_cEqM_trans x y z)
  | eqMemL x y z => exact cGB2ProvL_of_proof (gb2_cEqM_memL x y z)
  | eqMemR x y z => exact cGB2ProvL_of_proof (gb2_cEqM_memR x y z)

theorem cgb2Inconsistent_of_nd_bot (d : ND CGB2Ax [] .bot) : CGB2Inconsistent :=
  cgb2Inconsistent_of_cF (nd_to_cgb2 cgb2Ax_sound d)

end OpenTuring.ClassicalProof.Named
