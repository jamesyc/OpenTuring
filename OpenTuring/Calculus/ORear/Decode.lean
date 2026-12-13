module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
public import OpenTuring.Calculus.ORear.Codes
public import OpenTuring.ClassicalProof.Named.Syntax
public import OpenTuring.Encoding.Pairing.Cantor

/-!
# Constructive `ZFProvable` Decoder & Generic Syntactic Interpretation
(`OpenTuring.Calculus.ORear.Decode`)

Constructive (`permitted_axioms ⊆ ["propext", "Quot.sound"]`, no `Classical.choice` or `sorry`)
decoder `decodeZF : Nat → FOFormula` inverting `OpenTuring.Calculus.ORear.cantorPair` (`x +
(x+y)(x+y+1)/2`)
and generic syntactic interpretation theorem `zfProvable_interp_to_nd`:
any `(EqF, MemF)` interpretation in `ND Ax` satisfying equality/membership congruence and the 5
interpreted ZF axioms (`Ext, Rep, Pow, Uni, Inf`) validates EVERY `OpenTuring.Calculus.ORear.ZFProvable n`!
-/

@[expose] public section

namespace OpenTuring.Calculus.ORear

open OpenTuring.ClassicalProof.Named

/-! O'Rear's pairing increases the first coordinate along each diagonal. -/
open OpenTuring.Encoding.Pairing

def zfUnpair (n : Nat) : Nat × Nat := (Cantor.unpair n).swap

@[simp] theorem zfUnpair_cantorPair (x y : Nat) : zfUnpair (cantorPair x y) = (x, y) := by
  simp [zfUnpair, cantorPair_eq]

theorem cantorPair_zfUnpair (n : Nat) :
    cantorPair (zfUnpair n).1 (zfUnpair n).2 = n := by
  simp [zfUnpair, cantorPair_eq]

theorem left_le_cantorPair (x y : Nat) : x ≤ cantorPair x y := by
  rw [cantorPair_eq]
  exact Cantor.right_le y x

theorem right_le_cantorPair (x y : Nat) : y ≤ cantorPair x y := by
  rw [cantorPair_eq]
  exact Cantor.left_le y x

theorem zfUnpair_fst_le (n : Nat) : (zfUnpair n).1 ≤ n :=
  Cantor.unpair_right_le n

theorem zfUnpair_snd_le (n : Nat) : (zfUnpair n).2 ≤ n :=
  Cantor.unpair_left_le n

theorem zfUnpair_fst_lt_of_snd_pos {n : Nat} (h : 0 < (zfUnpair n).2) :
    (zfUnpair n).1 < n := by
  change 0 < (Cantor.unpair n).1 at h
  have hp := Cantor.right_lt_of_left_pos h (Cantor.unpair n).2
  rw [Cantor.pair_unpair] at hp
  exact hp

/-- Decode O'Rear Gödel numbers to named membership formulas. -/
def decodeZF (n : Nat) : FOFormula :=
  if (zfUnpair n).2 = 0 then
    let q := zfUnpair (zfUnpair n).1
    .eq q.1 q.2
  else if (zfUnpair n).2 = 1 then
    let q := zfUnpair (zfUnpair n).1
    .mem q.1 q.2
  else if _h2 : (zfUnpair n).2 = 2 then
    let q := zfUnpair (zfUnpair n).1
    .imp (decodeZF q.1) (decodeZF q.2)
  else if _h3 : (zfUnpair n).2 = 3 then
    .not (decodeZF (zfUnpair n).1)
  else if _h4 : (zfUnpair n).2 = 4 then
    let q := zfUnpair (zfUnpair n).1
    .all q.1 (decodeZF q.2)
  else .top
termination_by n
decreasing_by
  · have hlt : (zfUnpair n).1 < n := zfUnpair_fst_lt_of_snd_pos (by omega)
    exact Nat.lt_of_le_of_lt (zfUnpair_fst_le _) hlt
  · have hlt : (zfUnpair n).1 < n := zfUnpair_fst_lt_of_snd_pos (by omega)
    exact Nat.lt_of_le_of_lt (zfUnpair_snd_le _) hlt
  · exact zfUnpair_fst_lt_of_snd_pos (by omega)
  · have hlt : (zfUnpair n).1 < n := zfUnpair_fst_lt_of_snd_pos (by omega)
    exact Nat.lt_of_le_of_lt (zfUnpair_snd_le _) hlt

@[simp] theorem decodeZF_zfEq (x y : Nat) : decodeZF (OpenTuring.Calculus.ORear.zfEq x y) = .eq x y := by
  rw [decodeZF]; simp [OpenTuring.Calculus.ORear.zfEq]

@[simp] theorem decodeZF_zfMem (x y : Nat) : decodeZF (OpenTuring.Calculus.ORear.zfMem x y) = .mem x y :=
  by
  rw [decodeZF]; simp [OpenTuring.Calculus.ORear.zfMem]

@[simp] theorem decodeZF_zfImp (φ ψ : Nat) :
    decodeZF (OpenTuring.Calculus.ORear.zfImp φ ψ) = .imp (decodeZF φ) (decodeZF ψ) := by
  rw [decodeZF]; simp [OpenTuring.Calculus.ORear.zfImp]

@[simp] theorem decodeZF_zfNot (φ : Nat) :
    decodeZF (OpenTuring.Calculus.ORear.zfNot φ) = .not (decodeZF φ) := by
  rw [decodeZF]; simp [OpenTuring.Calculus.ORear.zfNot]

@[simp] theorem decodeZF_zfAll (x φ : Nat) :
    decodeZF (OpenTuring.Calculus.ORear.zfAll x φ) = .all x (decodeZF φ) := by
  rw [decodeZF]; simp [OpenTuring.Calculus.ORear.zfAll]

@[simp] theorem decodeZF_zfEx (x φ : Nat) :
    decodeZF (OpenTuring.Calculus.ORear.zfEx x φ) = .ex x (decodeZF φ) := by
  simp [OpenTuring.Calculus.ORear.zfEx]

@[simp] theorem decodeZF_zfAnd (φ ψ : Nat) :
    decodeZF (OpenTuring.Calculus.ORear.zfAnd φ ψ) = .and (decodeZF φ) (decodeZF ψ) := by
  simp [OpenTuring.Calculus.ORear.zfAnd]

/-! ## 3. Generic Syntactic Interpretation `ZFProvable → ND Ax` -/

/-- Generic syntactic interpretation of O'Rear's `ZFProvable` into `ND Ax` via ANY `(EqF, MemF)`! -/
theorem zfProvable_interp_to_nd {Ax : FOFormula → Prop} (EqF MemF : Nat → Nat → FOFormula)
    (hEq_free : ∀ v x y, v ≠ x → v ≠ y → (EqF x y).hasFree v = false)
    (hMem_free : ∀ v x y, v ≠ x → v ≠ y → (MemF x y).hasFree v = false)
    (hEq_refl : ∀ x, ND Ax [] (EqF x x))
    (hEq_b7 : ∀ x y, ND Ax [] (.ex x (EqF x y)))
    (hEq_trans : ∀ x y z, ND Ax [] (.imp (EqF x y) (.imp (EqF x z) (EqF y z))))
    (hMem_congrL : ∀ x y z, ND Ax [] (.imp (EqF x y) (.imp (MemF x z) (MemF y z))))
    (hMem_congrR : ∀ x y z, ND Ax [] (.imp (EqF x y) (.imp (MemF z x) (MemF z y))))
    (hExt : ND Ax [] ((decodeZF OpenTuring.Calculus.ORear.axExt).interp EqF MemF))
    (hRep : ∀ φ : Nat, ND Ax [] ((decodeZF (OpenTuring.Calculus.ORear.axRep φ)).interp EqF MemF))
    (hPow : ND Ax [] ((decodeZF OpenTuring.Calculus.ORear.axPow).interp EqF MemF))
    (hUni : ND Ax [] ((decodeZF OpenTuring.Calculus.ORear.axUni).interp EqF MemF))
    (hInf : ND Ax [] ((decodeZF OpenTuring.Calculus.ORear.axInf).interp EqF MemF))
    {n : Nat} (h : OpenTuring.Calculus.ORear.ZFProvable n) :
    ND Ax [] ((decodeZF n).interp EqF MemF) := by
  induction h with
  | moot => simpa [FOFormula.interp] using hEq_refl 0
  | mp _ _ ih1 ih2 =>
    simp only [decodeZF_zfImp, FOFormula.interp] at ih2
    exact .impE ih2 ih1
  | gen x _ ih =>
    simp only [decodeZF_zfAll, FOFormula.interp]
    exact ND.allI (fun _ hm => by cases hm) ih
  | b1 φ ψ χ =>
    simp only [OpenTuring.Calculus.ORear.axB1, decodeZF_zfImp, FOFormula.interp]
    exact ND.b1 _ _ _
  | b2 φ =>
    simp only [OpenTuring.Calculus.ORear.axB2, decodeZF_zfImp, decodeZF_zfNot, FOFormula.interp]
    exact ND.b2 _
  | b3 φ ψ =>
    simp only [OpenTuring.Calculus.ORear.axB3, decodeZF_zfImp, decodeZF_zfNot, FOFormula.interp]
    exact ND.b3 _ _
  | b4 x φ ψ =>
    simp only [OpenTuring.Calculus.ORear.axB4, decodeZF_zfImp, decodeZF_zfAll, FOFormula.interp]
    exact .allDist
  | b6a x y z hxz hzy =>
    simp only [OpenTuring.Calculus.ORear.axB6a, decodeZF_zfAnd, decodeZF_zfImp, decodeZF_zfAll,
      decodeZF_zfEq, decodeZF_zfMem, FOFormula.interp]
    exact ND.andI
      (ND.vacQuant_free (hEq_free z x y (Ne.symm hxz) hzy))
      (ND.vacQuant_free (hMem_free z x y (Ne.symm hxz) hzy))
  | b6b x y φ =>
    simp only [OpenTuring.Calculus.ORear.axB6b, decodeZF_zfImp, decodeZF_zfAll, FOFormula.interp]
    exact ND.allSwap x y _
  | b6c x φ =>
    simp only [OpenTuring.Calculus.ORear.axB6c, decodeZF_zfImp, decodeZF_zfEx, decodeZF_zfAll,
      FOFormula.interp]
    exact ND.b6c x _
  | b7 x y =>
    simp only [OpenTuring.Calculus.ORear.axB7, decodeZF_zfEx, decodeZF_zfEq, FOFormula.interp]
    exact hEq_b7 x y
  | b8a x y z =>
    simp only [OpenTuring.Calculus.ORear.axB8a, decodeZF_zfImp, decodeZF_zfEq, FOFormula.interp]
    exact hEq_trans x y z
  | b8b x y z =>
    simp only [OpenTuring.Calculus.ORear.axB8b, decodeZF_zfImp, decodeZF_zfEq, decodeZF_zfMem,
      FOFormula.interp]
    exact hMem_congrL x y z
  | b8c x y z =>
    simp only [OpenTuring.Calculus.ORear.axB8c, decodeZF_zfImp, decodeZF_zfEq, decodeZF_zfMem,
      FOFormula.interp]
    exact hMem_congrR x y z
  | ext => exact hExt
  | rep φ => exact hRep φ
  | pow => exact hPow
  | uni => exact hUni
  | inf => exact hInf

end OpenTuring.Calculus.ORear
