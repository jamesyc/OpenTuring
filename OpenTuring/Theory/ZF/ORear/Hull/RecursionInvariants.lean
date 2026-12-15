module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
public import OpenTuring.Theory.ZF.ORear.Hull.Recursion

import OpenTuring.Theory.ZF.ORear.Internal.Hull.RecursionRelation
import OpenTuring.Theory.ZF.ORear.Internal.Hull.LiftBasicSets

/-!
# Hull recursion II: uniqueness, invariants, and the orbit set
(`OpenTuring.Theory.ZF.ORear.Hull.RecursionInvariants`)
-/

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear

open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.ORear
open Internal.Hull (NDP toFormulaP liftBasicSetsKit)

theorem Sch2.usesVar_false {L H s1 s2 : Nat} (Φ : Sch2 L H s1 s2) (a b v : Nat)
    (ha : L ≤ a ∧ a < H ∨ a = s1 ∨ a = s2) (hb : L ≤ b ∧ b < H ∨ b = s1 ∨ b = s2)
    (hv1 : L ≤ v) (hv2 : v < H) (hva : v ≠ a) (hvb : v ≠ b) : (Φ.f a b).usesVar v = false := by
  rw [FOFormula.usesVar_eq_hasFree_or_hasBound, Φ.free a b v ha hb hv1 hv2 hva hvb,
    Φ.bound a b v ha hb (Or.inl ⟨hv1, hv2⟩)]
  rfl

theorem Sch1.usesVar_false {L H s1 s2 : Nat} (P : Sch1 L H s1 s2) (a v : Nat)
    (ha : L ≤ a ∧ a < H ∨ a = s1 ∨ a = s2)
    (hv1 : L ≤ v) (hv2 : v < H) (hva : v ≠ a) : (P.f a).usesVar v = false := by
  rw [FOFormula.usesVar_eq_hasFree_or_hasBound, P.free a v ha hv1 hv2 hva,
    P.bound a v ha (Or.inl ⟨hv1, hv2⟩)]
  rfl

/-- Uniqueness of attempt values at index `n`. -/
def fUB (n e c B : Nat) (Φ : Nat → Nat → FOFormula) : FOFormula :=
  .all (B + 17) (.all (B + 18) (.all (B + 25) (.all (B + 26)
    (.imp (fAttB (B + 17) e c B Φ) (.imp (fAttB (B + 18) e c B Φ)
      (.imp (fKPmB (B + 17) n (B + 25) B) (.imp (fKPmB (B + 18) n (B + 26) B)
        (.eq (B + 25) (B + 26)))))))))

/-- Invariant of attempt values at index `n`. -/
def fInvB (n e c B : Nat) (Φ : Nat → Nat → FOFormula) (P : Nat → FOFormula) : FOFormula :=
  .all (B + 17) (.imp (fAttB (B + 17) e c B Φ)
    (.all (B + 13) (.imp (fKPmB (B + 17) n (B + 13) B) (P (B + 13)))))

/-- `Φ` is functional. -/
def fFuncB (B : Nat) (Φ : Nat → Nat → FOFormula) : FOFormula :=
  .all (B + 20) (.all (B + 21) (.all (B + 22)
    (.imp (Φ (B + 20) (B + 21)) (.imp (Φ (B + 20) (B + 22)) (.eq (B + 21) (B + 22))))))

/-- `P` is preserved by `Φ`. -/
def fPresB (B : Nat) (Φ : Nat → Nat → FOFormula) (P : Nat → FOFormula) : FOFormula :=
  .all (B + 20) (.all (B + 21) (.imp (P (B + 20)) (.imp (Φ (B + 20) (B + 21)) (P (B + 21)))))

/-- Conclusion of the recursion theorem: a set `Q ∋ c`, closed under `Φ`, all of whose
members satisfy `P`. -/
def fRecConclB (c B : Nat) (Φ : Nat → Nat → FOFormula) (P : Nat → FOFormula) : FOFormula :=
  .ex (B + 34) (.and (.mem c (B + 34)) (.and
    (.all (B + 37) (.imp (.mem (B + 37) (B + 34))
      (.all (B + 38) (.imp (Φ (B + 37) (B + 38)) (.mem (B + 38) (B + 34))))))
    (.all (B + 37) (.imp (.mem (B + 37) (B + 34)) (P (B + 37))))))

private theorem zone8_to_40 {B e c v : Nat} (h : B ≤ v ∧ v < B + 8 ∨ v = e ∨ v = e) :
    B ≤ v ∧ v < B + 40 ∨ v = e ∨ v = c := by
  rcases h with ⟨h1, _⟩ | rfl | rfl
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)

def uSch (B e c : Nat) (he : e < B) (hc : c < B) (Φ : Sch2 B (B + 40) e c) :
    Sch1 B (B + 8) e e where
  f n := fUB n e c B Φ.f
  subst a x y ha hx hx' hy := by
    have hy40 : B ≤ y ∧ y < B + 40 ∨ y = e ∨ y = c := zone8_to_40 hy
    have ha8 : a < B + 8 := by rcases ha with ⟨_, h⟩ | rfl | rfl <;> omega
    have hy8 : y < B + 8 := by rcases hy with ⟨_, h⟩ | rfl | rfl <;> omega
    clear ha hy
    simp only [fUB, fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair]
    hygs [Φ.subst, hy40]
  bound a v ha hv := by
    have hv40 : B ≤ v ∧ v < B + 40 ∨ v = e ∨ v = c := zone8_to_40 hv
    have hv8 : v < B + 8 := by rcases hv with ⟨_, h⟩ | rfl | rfl <;> omega
    clear ha hv
    hygs [fUB, fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, Φ.bound, hv40]
  free a v ha hv hv' hva := by
    have ha8 : a < B + 8 := by rcases ha with ⟨_, h⟩ | rfl | rfl <;> omega
    clear ha
    hygs [fUB, fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, Φ.free, Φ.bound]

def invSch (B e c : Nat) (he : e < B) (hc : c < B) (Φ : Sch2 B (B + 40) e c)
    (P : Sch1 B (B + 40) e c) : Sch1 B (B + 8) e e where
  f n := fInvB n e c B Φ.f P.f
  subst a x y ha hx hx' hy := by
    have hy40 : B ≤ y ∧ y < B + 40 ∨ y = e ∨ y = c := zone8_to_40 hy
    have ha8 : a < B + 8 := by rcases ha with ⟨_, h⟩ | rfl | rfl <;> omega
    have hy8 : y < B + 8 := by rcases hy with ⟨_, h⟩ | rfl | rfl <;> omega
    clear ha hy
    simp only [fInvB, fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair]
    hygs [Φ.subst, P.subst, hy40]
  bound a v ha hv := by
    have hv40 : B ≤ v ∧ v < B + 40 ∨ v = e ∨ v = c := zone8_to_40 hv
    have hv8 : v < B + 8 := by rcases hv with ⟨_, h⟩ | rfl | rfl <;> omega
    clear ha hv
    hygs [fInvB, fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, Φ.bound, P.bound, hv40]
  free a v ha hv hv' hva := by
    have ha8 : a < B + 8 := by rcases ha with ⟨_, h⟩ | rfl | rfl <;> omega
    clear ha
    hygs [fInvB, fAttB, fA2B, fA3B, fKPmB, fKP, fSing, fUPair, Φ.free, Φ.bound, P.free, P.bound]

namespace H

theorem hyp10 {Γ : List FOFormula} {a b c d e f g i j k φ : FOFormula} :
    ND ZFAx (a :: b :: c :: d :: e :: f :: g :: i :: j :: k :: φ :: Γ) φ :=
  ND.weaken1 hyp9

theorem eqSubRev' {Γ : List FOFormula} {x y : Nat} {φ ψ : FOFormula} (hbx : φ.hasBound x = false)
    (hby : φ.hasBound y = false) (heq : φ.subst x y = ψ) (he : ND ZFAx Γ (.eq x y))
    (hψ : ND ZFAx Γ ψ) : ND ZFAx Γ φ :=
  ND.eqSubstRev hbx hby he (heq ▸ hψ)

theorem allE2' {Γ : List FOFormula} {x1 y1 x2 y2 : Nat} {φ ψ : FOFormula}
    (h1 : (FOFormula.all x2 φ).hasBound x1 = false) (h2 : (FOFormula.all x2 φ).hasBound y1 = false)
    (h3 : (φ.subst x1 y1).hasBound x2 = false) (h4 : (φ.subst x1 y1).hasBound y2 = false)
    (hx : x2 ≠ x1) (heq : (φ.subst x1 y1).subst x2 y2 = ψ)
    (d : ND ZFAx Γ (.all x1 (.all x2 φ))) : ND ZFAx Γ ψ := by
  have d1 := ND.allE h1 h2 d
  have e : (FOFormula.all x2 φ).subst x1 y1 = .all x2 (φ.subst x1 y1) := by
    simp only [FOFormula.subst, ite_eq_right hx]
  rw [e] at d1
  exact heq ▸ ND.allE h3 h4 d1

theorem allE3' {Γ : List FOFormula} {x1 y1 x2 y2 x3 y3 : Nat} {φ ψ : FOFormula}
    (h1 : (FOFormula.all x2 (.all x3 φ)).hasBound x1 = false)
    (h2 : (FOFormula.all x2 (.all x3 φ)).hasBound y1 = false)
    (h3 : (FOFormula.all x3 (φ.subst x1 y1)).hasBound x2 = false)
    (h4 : (FOFormula.all x3 (φ.subst x1 y1)).hasBound y2 = false)
    (h5 : ((φ.subst x1 y1).subst x2 y2).hasBound x3 = false)
    (h6 : ((φ.subst x1 y1).subst x2 y2).hasBound y3 = false)
    (hx21 : x2 ≠ x1) (hx31 : x3 ≠ x1) (hx32 : x3 ≠ x2)
    (heq : ((φ.subst x1 y1).subst x2 y2).subst x3 y3 = ψ)
    (d : ND ZFAx Γ (.all x1 (.all x2 (.all x3 φ)))) : ND ZFAx Γ ψ := by
  have d1 := ND.allE h1 h2 d
  have e1 : (FOFormula.all x2 (.all x3 φ)).subst x1 y1 = .all x2 (.all x3 (φ.subst x1 y1)) := by
    simp only [FOFormula.subst, ite_eq_right hx21, ite_eq_right hx31]
  rw [e1] at d1
  have d2 := ND.allE h3 h4 d1
  have e2 : (FOFormula.all x3 (φ.subst x1 y1)).subst x2 y2 =
    .all x3 ((φ.subst x1 y1).subst x2 y2) := by
    simp only [FOFormula.subst, ite_eq_right hx32]
  rw [e2] at d2
  exact heq ▸ ND.allE h5 h6 d2

theorem uniq (kB : BasicSetsKit) (Γ : List FOFormula) (B N e c : Nat) (hN : N < B) (he : e < B)
    (hc : c < B) (hNe : N ≠ e) (_hNc : N ≠ c) (_hec : e ≠ c) (Φ : Sch2 B (B + 40) e c) :
    ND ZFAx Γ (.imp (fNatB N e B) (.imp (fFuncB B Φ.f)
      (.all B (.imp (.mem B N) (fUB B e c B Φ.f))))) :=
  NDP.retract (Internal.Hull.H.uniq (liftBasicSetsKit kB) (Γ.map toFormulaP) B N e c hN he hc hNe
    _hNc _hec Φ.toSchema)

theorem inv (kB : BasicSetsKit) (Γ : List FOFormula) (B N e c : Nat) (hN : N < B) (he : e < B)
    (hc : c < B) (hNe : N ≠ e) (_hNc : N ≠ c) (_hec : e ≠ c) (Φ : Sch2 B (B + 40) e c)
    (P : Sch1 B (B + 40) e c) :
    ND ZFAx Γ (.imp (fNatB N e B) (.imp (P.f c) (.imp (fPresB B Φ.f P.f)
      (.all B (.imp (.mem B N) (fInvB B e c B Φ.f P.f)))))) :=
  NDP.retract (Internal.Hull.H.inv (liftBasicSetsKit kB) (Γ.map toFormulaP) B N e c hN he hc hNe
    _hNc _hec Φ.toSchema P.toSchema)

end H

end OpenTuring.Theory.ZF.ORear
