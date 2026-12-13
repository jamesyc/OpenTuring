module
public import OpenTuring.Calculus.CGB2.Named.Debruijn.Syntax

open OpenTuring.Logic.Membership (Closed rename)

/-! Closed named formulas can be represented in the shared de Bruijn
calculus. The roundtrip is proved inside the named natural deduction system. -/

@[expose] public section
namespace OpenTuring.Calculus.CGB2.Named.Debruijn
open OpenTuring.ClassicalProof.Named

def namedHeight : FOFormula → Nat
  | .bot | .eq _ _ | .mem _ _ => 0
  | .imp p q => max (namedHeight p) (namedHeight q)
  | .all _ p => namedHeight p + 1

def namedSize : FOFormula → Nat
  | .bot | .eq _ _ | .mem _ _ => 0
  | .imp p q => namedSize p + namedSize q + 1
  | .all _ p => namedSize p + 1

def lower (σ : Nat → Nat) : FOFormula → OpenTuring.Logic.Membership.Formula
  | .bot => .bot
  | .eq x y => .eq (σ x) (σ y)
  | .mem x y => .mem (σ x) (σ y)
  | .imp p q => .imp (lower σ p) (lower σ q)
  | .all x p => .all (lower (fun y => if y = x then 0 else σ y + 1) p)

def canonical (σ : Nat → Nat) : FOFormula → FOFormula
  | .bot => .bot
  | .eq x y => .eq (σ x) (σ y)
  | .mem x y => .mem (σ x) (σ y)
  | .imp p q => .imp (canonical σ p) (canonical σ q)
  | .all x p => .all (namedHeight p) (canonical (OpenTuring.Store.set σ x (namedHeight p)) p)

@[simp] theorem height_lower (p : FOFormula) (σ : Nat → Nat) :
    height (lower σ p) = namedHeight p := by
  induction p generalizing σ <;> simp_all [lower, height, namedHeight]

theorem encode_lower (p : FOFormula) (ρ σ : Nat → Nat) :
    encode ρ (lower σ p) = canonical (ρ ∘ σ) p := by
  induction p generalizing ρ σ with
  | bot | eq | mem => rfl
  | imp p q ip iq => simp only [lower, encode, canonical, ip, iq]
  | all x p ih =>
    simp only [lower, encode, height_lower, canonical, ih]
    congr 2
    funext y
    by_cases same : y = x <;> simp [OpenTuring.Logic.Membership.pushValue, OpenTuring.Store.set, same]

@[simp] theorem namedHeight_subst (p : FOFormula) (x y : Nat) :
    namedHeight (p.subst x y) = namedHeight p := by
  induction p with
  | bot | eq | mem => rfl
  | imp p q ip iq => simp [FOFormula.subst, namedHeight, ip, iq]
  | all z p ih => by_cases same : z = x <;> simp [FOFormula.subst, same, namedHeight, ih]

@[simp] theorem namedSize_subst (p : FOFormula) (x y : Nat) :
    namedSize (p.subst x y) = namedSize p := by
  induction p with
  | bot | eq | mem => rfl
  | imp p q ip iq => simp [FOFormula.subst, namedSize, ip, iq]
  | all z p ih => by_cases same : z = x <;> simp [FOFormula.subst, same, namedSize, ih]

theorem canonical_subst (p : FOFormula) (σ : Nat → Nat) (x y : Nat)
    (hx : p.hasBound x = false) (hy : p.hasBound y = false) :
    canonical σ (p.subst x y) = canonical (fun z => σ (if z = x then y else z)) p := by
  induction p generalizing σ with
  | bot => rfl
  | eq a b | mem a b =>
    by_cases ax : a = x <;> by_cases bx : b = x <;> simp [FOFormula.subst, canonical, ax, bx]
  | imp p q ip iq =>
    simp only [FOFormula.hasBound, Bool.or_eq_false_iff] at hx hy
    simp only [FOFormula.subst, canonical, ip _ hx.1 hy.1, iq _ hx.2 hy.2]
  | all z p ih =>
    simp only [FOFormula.hasBound, Bool.or_eq_false_iff, natEq_eq_false] at hx hy
    simp only [FOFormula.subst, Ne.symm hx.1, ite_false, canonical, namedHeight_subst,
      ih _ hx.2 hy.2]
    congr 2
    funext a
    by_cases ax : a = x <;> by_cases az : a = z <;>
      simp_all [OpenTuring.Store.set]

def Clean : FOFormula → Prop
  | .bot | .eq _ _ | .mem _ _ => True
  | .imp p q => Clean p ∧ Clean q
  | .all x p => p.hasBound x = false ∧ Clean p

theorem clean_subst {p : FOFormula} (clean : Clean p) (x y : Nat) : Clean (p.subst x y) := by
  induction p with
  | bot | eq | mem => trivial
  | imp p q ip iq => exact ⟨ip clean.1, iq clean.2⟩
  | all z p ih =>
    by_cases same : z = x
    · simpa only [FOFormula.subst, same, ite_true] using clean
    · simpa only [FOFormula.subst, same, ite_false, Clean, FOFormula.hasBound_subst] using
        And.intro clean.1 (ih clean.2)

theorem clean_renameBinders (p : FOFormula) (B : Nat) : Clean (p.renameBinders B).1 := by
  induction p generalizing B with
  | bot | eq | mem => trivial
  | imp p q ip iq => exact ⟨ip B, iq _⟩
  | all x p ih =>
    let r := p.renameBinders (max B (max (x + 1) p.freshVar))
    let y := max r.2 (max (x + 1) r.1.freshVar)
    change Clean (.all y (r.1.subst x y))
    refine ⟨?_, clean_subst (ih _) x y⟩
    rw [FOFormula.hasBound_subst]
    exact FOFormula.hasBound_eq_false_of_usesVar
      (FOFormula.usesVar_of_ge_freshVar _ (by dsimp [y]; omega))

@[simp] theorem namedHeight_renameBinders (p : FOFormula) (B : Nat) :
    namedHeight (p.renameBinders B).1 = namedHeight p := by
  induction p generalizing B with
  | bot | eq | mem => rfl
  | imp p q ip iq => simp [FOFormula.renameBinders, namedHeight, ip, iq]
  | all x p ih => simp [FOFormula.renameBinders, namedHeight, ih]

theorem canonical_equivalent {Ax : FOFormula → Prop} (p : FOFormula) (clean : Clean p)
    (high : ∀ x < namedHeight p, p.usesVar x = false) :
    ND Ax [] (.iff p (canonical id p)) := by
  induction size : namedSize p using Nat.strongRecOn generalizing p with
  | ind size ih =>
    cases p with
    | bot => exact ND.iffRefl _
    | eq x y => exact ND.iffRefl _
    | mem x y => exact ND.iffRefl _
    | imp p q =>
      have hp : ∀ x < namedHeight p, p.usesVar x = false := by
        intro x hx
        exact (Bool.or_eq_false_iff.mp (high x (Nat.lt_of_lt_of_le hx (Nat.le_max_left _ _)))).1
      have hq : ∀ x < namedHeight q, q.usesVar x = false := by
        intro x hx
        exact (Bool.or_eq_false_iff.mp (high x (Nat.lt_of_lt_of_le hx (Nat.le_max_right _ _)))).2
      exact ND.impCongr (ih (namedSize p) (by simp only [namedSize] at size; omega) p clean.1 hp rfl)
        (ih (namedSize q) (by simp only [namedSize] at size; omega) q clean.2 hq rfl)
    | all x p =>
      let b := namedHeight p
      have fresh : p.usesVar b = false :=
        (Bool.or_eq_false_iff.mp (high b (Nat.lt_succ_self _))).2
      have lowerHigh : ∀ z < namedHeight (p.subst x b), (p.subst x b).usesVar z = false := by
        intro z hz
        have earlier : z < b := by simpa only [namedHeight_subst] using hz
        apply FOFormula.usesVar_subst_ne (Nat.ne_of_lt earlier)
        exact (Bool.or_eq_false_iff.mp (high z (by dsimp [b] at earlier; simpa only [namedHeight] using Nat.lt_succ_of_lt earlier))).2
      have inner := ih (namedSize (p.subst x b))
        (by simp only [namedSize_subst, namedSize] at size ⊢; omega)
        (p.subst x b) (clean_subst clean.2 x b) lowerHigh rfl
      have rename := ND.alphaRename_nil (Ax := Ax) clean.1 fresh
      have nested := ND.allCongr_nil (x := b) inner
      have same : canonical id (p.subst x b) = canonical (OpenTuring.Store.set id x b) p := by
        exact canonical_subst p id x b clean.1
          (FOFormula.hasBound_eq_false_of_usesVar fresh)
      change ND Ax [] (.iff (.all x p) (.all b (canonical (OpenTuring.Store.set id x b) p)))
      rw [← same]
      exact ND.iffTrans rename nested

end OpenTuring.Calculus.CGB2.Named.Debruijn
