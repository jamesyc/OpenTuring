/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Theory.ZF.ORear.Internal.Hull.PredicateFormula
public import OpenTuring.Theory.ZF.ORear.BasicSets.Collection
public import OpenTuring.Theory.ZF.ORear.Stages.Laws

/-! Natural deduction with pure proofs, tracking variable bounds and predicate arities. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal.Hull

open OpenTuring.Calculus.ORear
open OpenTuring.ClassicalProof.Named
open OpenTuring.Theory.ZF.ORear

/-- Structural injection from pure `FOFormula` into `FOFormulaP`. -/
def toFormulaP : FOFormula → FOFormulaP
  | .bot => .bot
  | .eq x y => .eq x y
  | .mem x y => .mem x y
  | .imp φ ψ => .imp (toFormulaP φ) (toFormulaP ψ)
  | .all x φ => .all x (toFormulaP φ)

@[simp] theorem toFormulaP_bot : toFormulaP .bot = .bot := rfl
@[simp] theorem toFormulaP_eq (x y : Nat) : toFormulaP (.eq x y) = .eq x y := rfl
@[simp] theorem toFormulaP_mem (x y : Nat) : toFormulaP (.mem x y) = .mem x y := rfl
@[simp] theorem toFormulaP_imp (φ ψ : FOFormula) :
    toFormulaP (.imp φ ψ) = .imp (toFormulaP φ) (toFormulaP ψ) := rfl
@[simp] theorem toFormulaP_all (x : Nat) (φ : FOFormula) :
    toFormulaP (.all x φ) = .all x (toFormulaP φ) := rfl
@[simp] theorem toFormulaP_not (φ : FOFormula) : toFormulaP φ.not = (toFormulaP φ).not := rfl
@[simp] theorem toFormulaP_or (φ ψ : FOFormula) :
    toFormulaP (φ.or ψ) = (toFormulaP φ).or (toFormulaP ψ) := rfl
@[simp] theorem toFormulaP_and (φ ψ : FOFormula) :
    toFormulaP (φ.and ψ) = (toFormulaP φ).and (toFormulaP ψ) := rfl
@[simp] theorem toFormulaP_iff (φ ψ : FOFormula) :
    toFormulaP (φ.iff ψ) = (toFormulaP φ).iff (toFormulaP ψ) := rfl
@[simp] theorem toFormulaP_ex (x : Nat) (φ : FOFormula) :
    toFormulaP (φ.ex x) = (toFormulaP φ).ex x := rfl

@[simp] theorem toFormulaP_predLenOK : ∀ φ : FOFormula, (toFormulaP φ).predLenOK = true
  | .bot | .eq _ _ | .mem _ _ => rfl
  | .imp φ ψ => by simp [FOFormulaP.predLenOK, toFormulaP_predLenOK φ, toFormulaP_predLenOK ψ]
  | .all _ φ => toFormulaP_predLenOK φ

@[simp] theorem toFormulaP_usesVar (v : Nat) :
    ∀ φ : FOFormula, (toFormulaP φ).usesVar v = φ.usesVar v
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .imp φ ψ =>
    by simp [toFormulaP, FOFormulaP.usesVar, FOFormula.usesVar, toFormulaP_usesVar v φ,
      toFormulaP_usesVar v ψ]
  | .all x φ => by simp [toFormulaP, FOFormulaP.usesVar, FOFormula.usesVar, toFormulaP_usesVar v φ]

@[simp] theorem toFormulaP_hasFree (v : Nat) :
    ∀ φ : FOFormula, (toFormulaP φ).hasFree v = φ.hasFree v
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .imp φ ψ =>
    by simp [toFormulaP, FOFormulaP.hasFree, FOFormula.hasFree, toFormulaP_hasFree v φ,
      toFormulaP_hasFree v ψ]
  | .all x φ => by simp [toFormulaP, FOFormulaP.hasFree, FOFormula.hasFree, toFormulaP_hasFree v φ]

@[simp] theorem toFormulaP_hasBound (v : Nat) :
    ∀ φ : FOFormula, (toFormulaP φ).hasBound v = φ.hasBound v
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .imp φ ψ =>
    by simp [toFormulaP, FOFormulaP.hasBound, FOFormula.hasBound, toFormulaP_hasBound v φ,
      toFormulaP_hasBound v ψ]
  | .all x φ =>
    by simp [toFormulaP, FOFormulaP.hasBound, FOFormula.hasBound, toFormulaP_hasBound v φ]

@[simp] theorem toFormulaP_subst (x y : Nat) :
    ∀ φ : FOFormula, (toFormulaP φ).subst x y = toFormulaP (φ.subst x y)
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .imp φ ψ =>
    by simp [toFormulaP, FOFormulaP.subst, FOFormula.subst, toFormulaP_subst x y φ,
      toFormulaP_subst x y ψ]
  | .all w φ =>
    by by_cases hw : w = x <;> simp [toFormulaP, FOFormulaP.subst, FOFormula.subst, hw,
      toFormulaP_subst x y φ]

@[simp] theorem toFormulaP_fSub (B a b : Nat) :
    toFormulaP (fSub B a b) = .all B (.imp (.mem B a) (.mem B b)) := rfl

@[simp] theorem toFormulaP_fRegOn (B h : Nat) :
    toFormulaP (fRegOn B h) =
      .all B (.imp (.and (toFormulaP (fSub (B + 1) B h)) (.ex (B + 1) (.mem (B + 1) B)))
        (.ex (B + 1) (.and (.mem (B + 1) B)
          (.all (B + 2) (.imp (.mem (B + 2) B) (.not (.mem (B + 2) (B + 1)))))))) := rfl

/-- `ZFAxP` mirrors `ZFAx` over `FOFormulaP` (allowing `.pred` inside Replacement instances). -/
def foAxRepRhsP (φ : FOFormulaP) : FOFormulaP :=
  .ex 3 (.and (.mem 3 0) (.all 1 φ))

def foAxRepP (φ : FOFormulaP) : FOFormulaP :=
  .imp (.all 3 (.ex 1 (.all 2 (.imp (.all 1 φ) (.eq 2 1)))))
    (.ex 1 (.all 2 (.iff (.mem 2 1) (foAxRepRhsP φ))))

inductive ZFAxP : FOFormulaP → Prop where
  | ext : ZFAxP (toFormulaP foAxExt)
  | rep (φ : FOFormulaP) : ZFAxP (foAxRepP φ)
  | pow : ZFAxP (toFormulaP foAxPow)
  | uni : ZFAxP (toFormulaP foAxUni)
  | inf : ZFAxP (toFormulaP foAxInf)

@[simp] theorem toFormulaP_foAxRep (φ : FOFormula) :
    toFormulaP (foAxRep φ) = foAxRepP (toFormulaP φ) := rfl

theorem ZFAxP.ofPure {ψ : FOFormula} (h : ZFAx ψ) : ZFAxP (toFormulaP ψ) := by
  cases h with
  | ext => exact .ext
  | rep φ => rw [toFormulaP_foAxRep]; exact .rep (toFormulaP φ)
  | pow => exact .pow
  | uni => exact .uni
  | inf => exact .inf


inductive NDP (Ax : FOFormulaP → Prop) : List FOFormulaP → FOFormulaP → Type where
  | ax {Γ φ} : Ax φ → NDP Ax Γ φ
  | hyp {Γ φ} : φ ∈ Γ → NDP Ax Γ φ
  | weaken {Γ φ} (ψ) : NDP Ax Γ φ → NDP Ax (ψ :: Γ) φ
  | impI {Γ φ ψ} : NDP Ax (φ :: Γ) ψ → NDP Ax Γ (.imp φ ψ)
  | impE {Γ φ ψ} : NDP Ax Γ (.imp φ ψ) → NDP Ax Γ φ → NDP Ax Γ ψ
  | efq {Γ} (φ) : NDP Ax Γ .bot → NDP Ax Γ φ
  | dne {Γ φ} : NDP Ax Γ (.imp (.imp φ .bot) .bot) → NDP Ax Γ φ
  | allI {x Γ φ} : FOFormulaP.freshCtx x Γ = true → NDP Ax Γ φ → NDP Ax Γ (.all x φ)
  | allE {x y Γ φ} : φ.hasBound x = false → φ.hasBound y = false →
      NDP Ax Γ (.all x φ) → NDP Ax Γ (φ.subst x y)
  | allDist {x Γ φ ψ} : NDP Ax Γ (.all x (.imp φ ψ)) → NDP Ax Γ (.imp (.all x φ) (.all x ψ))
  | eqRefl {Γ} (x) : NDP Ax Γ (.eq x x)
  | eqTrans {Γ} (x y z) : NDP Ax Γ (.imp (.eq x y) (.imp (.eq x z) (.eq y z)))
  | eqMemL {Γ} (x y z) : NDP Ax Γ (.imp (.eq x y) (.imp (.mem x z) (.mem y z)))
  | eqMemR {Γ} (x y z) : NDP Ax Γ (.imp (.eq x y) (.imp (.mem z x) (.mem z y)))
  | eqPred {Γ p} (xs : List Nat) (idx y : Nat) (hidx : idx < xs.length) (hok : 2 ≤
      xs.length := by decide) :
      NDP Ax Γ (.imp (.eq (xs[idx]'hidx) y)
        (.imp (.pred p xs hok) (.pred p (xs.set idx y) (by rw [List.length_set]; exact hok))))
  | ofPure {Γ₀ φ₀} : (∀ ψ, ZFAx ψ → Ax (toFormulaP ψ)) → ND ZFAx Γ₀ φ₀ →
      NDP Ax (Γ₀.map toFormulaP) (toFormulaP φ₀)

def NDP.varBound {Ax : FOFormulaP → Prop} : ∀ {Γ φ}, NDP Ax Γ φ → Nat
  | Γ, φ, .ax _ => max φ.freshVar (FOFormulaP.ctxFreshVar Γ)
  | Γ, φ, .hyp _ => max φ.freshVar (FOFormulaP.ctxFreshVar Γ)
  | _, _, .weaken ψ d => max ψ.freshVar d.varBound
  | _, _, .impI d => d.varBound
  | _, _, .impE d1 d2 => max d1.varBound d2.varBound
  | _, φ, .efq _ d => max φ.freshVar d.varBound
  | _, _, .dne d => d.varBound
  | _, _, .allI (x := x) _ d => max (x + 1) d.varBound
  | _, _, .allE (x := x) (y := y) _ _ d => max (x + 1) (max (y + 1) d.varBound)
  | _, _, .allDist (x := x) d => max (x + 1) d.varBound
  | Γ, _, .eqRefl x => max (x + 1) (FOFormulaP.ctxFreshVar Γ)
  | Γ, _, .eqTrans x y z => max (x + 1) (max (y + 1) (max (z + 1) (FOFormulaP.ctxFreshVar Γ)))
  | Γ, _, .eqMemL x y z => max (x + 1) (max (y + 1) (max (z + 1) (FOFormulaP.ctxFreshVar Γ)))
  | Γ, _, .eqMemR x y z => max (x + 1) (max (y + 1) (max (z + 1) (FOFormulaP.ctxFreshVar Γ)))
  | Γ, _, .eqPred xs _ y _ _ =>
    max (y + 1) (max (FOFormulaP.listFreshVar xs) (FOFormulaP.ctxFreshVar Γ))
  | _, _, .ofPure (Γ₀ := Γ₀) (φ₀ := φ₀) _ _ =>
    max (toFormulaP φ₀).freshVar (FOFormulaP.ctxFreshVar (Γ₀.map toFormulaP))

def NDP.predLenOK {Ax : FOFormulaP → Prop} : ∀ {Γ φ}, NDP Ax Γ φ → Bool
  | Γ, φ, .ax _ => φ.predLenOK && FOFormulaP.ctxPredLenOK Γ
  | Γ, _, .hyp _ => FOFormulaP.ctxPredLenOK Γ
  | _, _, .weaken ψ d => ψ.predLenOK && d.predLenOK
  | _, _, .impI d => d.predLenOK
  | _, _, .impE d1 d2 => d1.predLenOK && d2.predLenOK
  | _, φ, .efq _ d => φ.predLenOK && d.predLenOK
  | _, _, .dne d => d.predLenOK
  | _, _, .allI _ d => d.predLenOK
  | _, _, .allE _ _ d => d.predLenOK
  | _, _, .allDist d => d.predLenOK
  | Γ, _, .eqRefl _ => FOFormulaP.ctxPredLenOK Γ
  | Γ, _, .eqTrans _ _ _ => FOFormulaP.ctxPredLenOK Γ
  | Γ, _, .eqMemL _ _ _ => FOFormulaP.ctxPredLenOK Γ
  | Γ, _, .eqMemR _ _ _ => FOFormulaP.ctxPredLenOK Γ
  | Γ, _, .eqPred xs _ _ _ _ => decide (2 ≤ xs.length) && FOFormulaP.ctxPredLenOK Γ
  | _, _, .ofPure _ _ => true

theorem NDP.predLenOK_always {Ax : FOFormulaP → Prop} :
    ∀ {Γ φ} (d : NDP Ax Γ φ), d.predLenOK = true
  | Γ, φ, .ax _ =>
    by simp [NDP.predLenOK, FOFormulaP.predLenOK_always, FOFormulaP.ctxPredLenOK_always]
  | Γ, _, .hyp _ => FOFormulaP.ctxPredLenOK_always Γ
  | _, _, .weaken ψ d =>
    by simp [NDP.predLenOK, FOFormulaP.predLenOK_always ψ, NDP.predLenOK_always d]
  | _, _, .impI d => NDP.predLenOK_always d
  | _, _, .impE d1 d2 => by simp [NDP.predLenOK, NDP.predLenOK_always d1, NDP.predLenOK_always d2]
  | _, φ, .efq _ d => by simp [NDP.predLenOK, FOFormulaP.predLenOK_always φ, NDP.predLenOK_always d]
  | _, _, .dne d => NDP.predLenOK_always d
  | _, _, .allI _ d => NDP.predLenOK_always d
  | _, _, .allE _ _ d => NDP.predLenOK_always d
  | _, _, .allDist d => NDP.predLenOK_always d
  | Γ, _, .eqRefl _ => FOFormulaP.ctxPredLenOK_always Γ
  | Γ, _, .eqTrans _ _ _ => FOFormulaP.ctxPredLenOK_always Γ
  | Γ, _, .eqMemL _ _ _ => FOFormulaP.ctxPredLenOK_always Γ
  | Γ, _, .eqMemR _ _ _ => FOFormulaP.ctxPredLenOK_always Γ
  | Γ, _, .eqPred xs _ _ _ hok => by
    simp [NDP.predLenOK, decide_eq_true hok, FOFormulaP.ctxPredLenOK_always]
  | _, _, .ofPure _ _ => rfl

private theorem listFreshVar_set_le (y : Nat) :
    ∀ (xs : List Nat) (idx : Nat),
      FOFormulaP.listFreshVar (xs.set idx y) ≤ max (y + 1) (FOFormulaP.listFreshVar xs)
  | [], _ => by simp [FOFormulaP.listFreshVar]
  | a :: xs, 0 => by simp [FOFormulaP.listFreshVar]; omega
  | a :: xs, idx + 1 => by
    have ih := listFreshVar_set_le y xs idx
    simp only [List.set_cons_succ, FOFormulaP.listFreshVar]
    omega

private theorem freshVar_le_ctxFreshVar {Γ : List FOFormulaP} {φ : FOFormulaP} (h : φ ∈ Γ) :
    φ.freshVar ≤ FOFormulaP.ctxFreshVar Γ := by
  induction Γ with
  | nil => nomatch h
  | cons a Γ ih =>
    simp only [FOFormulaP.ctxFreshVar]
    cases h with
    | head => exact Nat.le_max_left _ _
    | tail _ ht => exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)

private theorem mem_le_listFreshVar {v : Nat} :
    ∀ {xs : List Nat}, v ∈ xs → v + 1 ≤ FOFormulaP.listFreshVar xs
  | [], h => nomatch h
  | _ :: _, .head _ => Nat.le_max_left _ _
  | _ :: _, .tail _ ht => Nat.le_trans (mem_le_listFreshVar ht) (Nat.le_max_right _ _)

theorem NDP.freshVar_le_varBound {Ax : FOFormulaP → Prop} :
    ∀ {Γ φ} (d : NDP Ax Γ φ), φ.freshVar ≤ d.varBound ∧ FOFormulaP.ctxFreshVar Γ ≤ d.varBound
  | Γ, φ, .ax _ => by dsimp only [NDP.varBound]; exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  | Γ, φ, .hyp h => by
    dsimp only [NDP.varBound]
    exact ⟨Nat.le_trans (freshVar_le_ctxFreshVar h) (Nat.le_max_right _ _), Nat.le_max_right _ _⟩
  | _, φ, .weaken ψ d => by
    have ih := d.freshVar_le_varBound
    dsimp only [NDP.varBound, FOFormulaP.ctxFreshVar]
    omega
  | Γ, .imp φ ψ, .impI d => by
    have ih := d.freshVar_le_varBound
    simp only [FOFormulaP.ctxFreshVar] at ih
    dsimp only [NDP.varBound, FOFormulaP.freshVar]; omega
  | Γ, ψ, .impE d1 d2 => by
    have ih1 := d1.freshVar_le_varBound
    have ih2 := d2.freshVar_le_varBound
    simp only [FOFormulaP.freshVar] at ih1
    dsimp only [NDP.varBound]; omega
  | Γ, φ, .efq _ d => by
    have ih := d.freshVar_le_varBound
    dsimp only [NDP.varBound]
    exact ⟨Nat.le_max_left _ _, Nat.le_trans ih.2 (Nat.le_max_right _ _)⟩
  | Γ, φ, .dne d => by
    have ih := d.freshVar_le_varBound
    simp only [FOFormulaP.freshVar, Nat.max_zero] at ih
    dsimp only [NDP.varBound]
    exact ih
  | Γ, .all x φ, .allI _ d => by
    have ih := d.freshVar_le_varBound
    dsimp only [NDP.varBound, FOFormulaP.freshVar]; omega
  | Γ, _, .allE (x := x) (y := y) (φ := φ₀) _ _ d => by
    have ih := d.freshVar_le_varBound
    simp only [FOFormulaP.freshVar] at ih
    have hle := FOFormulaP.freshVar_subst_le (x := x) (y := y) φ₀
    dsimp only [NDP.varBound]; omega
  | Γ, .imp (.all x φ) (.all _ ψ), .allDist d => by
    have ih := d.freshVar_le_varBound
    simp only [FOFormulaP.freshVar] at ih ⊢
    dsimp only [NDP.varBound]; omega
  | Γ, _, .eqRefl x => by
    dsimp only [NDP.varBound, FOFormulaP.freshVar]
    omega
  | Γ, _, .eqTrans x y z => by
    dsimp only [NDP.varBound, FOFormulaP.freshVar]
    omega
  | Γ, _, .eqMemL x y z => by
    dsimp only [NDP.varBound, FOFormulaP.freshVar]
    omega
  | Γ, _, .eqMemR x y z => by
    dsimp only [NDP.varBound, FOFormulaP.freshVar]
    omega
  | Γ, _, .eqPred xs idx y hidx _ => by
    have hset := listFreshVar_set_le y xs idx
    have hmem : xs[idx]'hidx + 1 ≤ FOFormulaP.listFreshVar xs :=
      mem_le_listFreshVar (List.getElem_mem hidx)
    dsimp only [NDP.varBound, FOFormulaP.freshVar]
    omega
  | _, _, .ofPure (Γ₀ := Γ₀) (φ₀ := φ₀) _ _ => by
    dsimp only [NDP.varBound]; exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩

private theorem predLenOK_of_mem {Γ : List FOFormulaP} {φ : FOFormulaP}
    (hΓ : FOFormulaP.ctxPredLenOK Γ = true) (h : φ ∈ Γ) : φ.predLenOK = true := by
  induction Γ with
  | nil => nomatch h
  | cons a Γ ih =>
    simp only [FOFormulaP.ctxPredLenOK, Bool.and_eq_true] at hΓ
    cases h with
    | head => exact hΓ.1
    | tail _ ht => exact ih hΓ.2 ht

private theorem ctxPredLenOK_map_toFormulaP :
    ∀ Γ₀ : List FOFormula, FOFormulaP.ctxPredLenOK (Γ₀.map toFormulaP) = true
  | [] => rfl
  | φ :: Γ => by simp [FOFormulaP.ctxPredLenOK, toFormulaP_predLenOK, ctxPredLenOK_map_toFormulaP Γ]

theorem NDP.predLenOK_spec {Ax : FOFormulaP → Prop} :
    ∀ {Γ φ} (d : NDP Ax Γ φ), d.predLenOK = true →
      φ.predLenOK = true ∧ FOFormulaP.ctxPredLenOK Γ = true
  | Γ, φ, .ax _, h => by simp only [NDP.predLenOK, Bool.and_eq_true] at h; exact h
  | Γ, φ, .hyp hm, h => ⟨predLenOK_of_mem h hm, h⟩
  | _, φ, .weaken ψ d, h => by
    simp only [NDP.predLenOK, Bool.and_eq_true] at h
    have ih := d.predLenOK_spec h.2
    exact ⟨ih.1, by simp [FOFormulaP.ctxPredLenOK, h.1, ih.2]⟩
  | Γ, .imp φ ψ, .impI d, h => by
    have ih := d.predLenOK_spec h
    simp only [FOFormulaP.ctxPredLenOK, Bool.and_eq_true] at ih
    exact ⟨by simp [FOFormulaP.predLenOK, ih.1, ih.2.1], ih.2.2⟩
  | Γ, ψ, .impE d1 d2, h => by
    simp only [NDP.predLenOK, Bool.and_eq_true] at h
    have ih1 := d1.predLenOK_spec h.1
    simp only [FOFormulaP.predLenOK, Bool.and_eq_true] at ih1
    exact ⟨ih1.1.2, ih1.2⟩
  | Γ, φ, .efq _ d, h => by
    simp only [NDP.predLenOK, Bool.and_eq_true] at h
    exact ⟨h.1, (d.predLenOK_spec h.2).2⟩
  | Γ, φ, .dne d, h => by
    have ih := d.predLenOK_spec h
    simp only [FOFormulaP.predLenOK, Bool.and_eq_true] at ih
    exact ⟨ih.1.1.1, ih.2⟩
  | Γ, .all x φ, .allI _ d, h => by
    have ih := d.predLenOK_spec h
    exact ⟨ih.1, ih.2⟩
  | Γ, _, .allE _ _ d, h => by
    have ih := d.predLenOK_spec h
    simp only [FOFormulaP.predLenOK] at ih
    exact ⟨by simpa [FOFormulaP.predLenOK_subst] using ih.1, ih.2⟩
  | Γ, .imp (.all x φ) (.all _ ψ), .allDist d, h => by
    have ih := d.predLenOK_spec h
    simp only [FOFormulaP.predLenOK, Bool.and_eq_true] at ih ⊢
    exact ⟨⟨ih.1.1, ih.1.2⟩, ih.2⟩
  | Γ, _, .eqRefl _, h => ⟨rfl, h⟩
  | Γ, _, .eqTrans _ _ _, h => ⟨rfl, h⟩
  | Γ, _, .eqMemL _ _ _, h => ⟨rfl, h⟩
  | Γ, _, .eqMemR _ _ _, h => ⟨rfl, h⟩
  | Γ, _, .eqPred xs _ _ _ _, h => by
    simp only [NDP.predLenOK, Bool.and_eq_true] at h
    refine ⟨?_, h.2⟩
    simpa [FOFormulaP.predLenOK, List.length_set] using h.1
  | _, _, .ofPure _ _, _ => ⟨toFormulaP_predLenOK _, ctxPredLenOK_map_toFormulaP _⟩


namespace NDP

section Derived
variable {Ax : FOFormulaP → Prop}

def hyp0 {Γ : List FOFormulaP} {φ : FOFormulaP} : NDP Ax (φ :: Γ) φ :=
  .hyp (List.Mem.head _)

def hyp1 {Γ : List FOFormulaP} {a φ : FOFormulaP} : NDP Ax (a :: φ :: Γ) φ :=
  .weaken a hyp0

def hyp2 {Γ : List FOFormulaP} {a b φ : FOFormulaP} : NDP Ax (a :: b :: φ :: Γ) φ :=
  .weaken a hyp1

def hyp3 {Γ : List FOFormulaP} {a b c φ : FOFormulaP} : NDP Ax (a :: b :: c :: φ :: Γ) φ :=
  .weaken a hyp2

def weaken1 {Γ : List FOFormulaP} {a φ : FOFormulaP} (d : NDP Ax Γ φ) : NDP Ax (a :: Γ) φ :=
  .weaken a d

def weakenNil {φ : FOFormulaP} (d : NDP Ax [] φ) : {Γ : List FOFormulaP} → NDP Ax Γ φ
  | [] => d
  | a :: Γ => .weaken a (weakenNil d (Γ := Γ))

def id (Γ : List FOFormulaP) (φ : FOFormulaP) : NDP Ax Γ (.imp φ φ) :=
  .impI hyp0

def absurd {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d1 : NDP Ax Γ φ) (d2 : NDP Ax Γ (.not φ)) :
    NDP Ax Γ ψ :=
  .efq ψ (.impE d2 d1)

def notI {Γ : List FOFormulaP} {φ : FOFormulaP} (d : NDP Ax (φ :: Γ) .bot) :
    NDP Ax Γ (.not φ) :=
  .impI d

def notE {Γ : List FOFormulaP} {φ : FOFormulaP} (d1 : NDP Ax Γ (.not φ)) (d2 : NDP Ax Γ φ) :
    NDP Ax Γ .bot :=
  .impE d1 d2

def efqE {Γ : List FOFormulaP} {φ : FOFormulaP} (d : NDP Ax Γ .bot) : NDP Ax Γ φ :=
  .efq φ d

def byContra {Γ : List FOFormulaP} {φ : FOFormulaP} (d : NDP Ax (.not φ :: Γ) .bot) :
    NDP Ax Γ φ :=
  .dne (.impI d)

def byCases {Γ : List FOFormulaP} {φ ψ : FOFormulaP}
    (d1 : NDP Ax (φ :: Γ) ψ) (d2 : NDP Ax (.not φ :: Γ) ψ) : NDP Ax Γ ψ := by
  refine .dne (.impI ?_)
  have hnotφ : NDP Ax (.not ψ :: Γ) (.not φ) :=
    notI (notE (φ := ψ) hyp1 (.impE (weaken1 (weaken1 (.impI d1))) hyp0))
  exact notE (φ := ψ) hyp0 (.impE (weaken1 (.impI d2)) hnotφ)

def cut {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d1 : NDP Ax Γ φ) (d2 : NDP Ax (φ :: Γ) ψ) :
    NDP Ax Γ ψ :=
  .impE (.impI d2) d1

def andI {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d1 : NDP Ax Γ φ) (d2 : NDP Ax Γ ψ) :
    NDP Ax Γ (.and φ ψ) :=
  notI (.impE (.impE hyp0 (weaken1 d1)) (weaken1 d2))

def andEL {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d : NDP Ax Γ (.and φ ψ)) :
    NDP Ax Γ φ :=
  byContra (notE (weaken1 d) (.impI (efqE (notE (φ := φ) hyp1 hyp0))))

def andER {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d : NDP Ax Γ (.and φ ψ)) :
    NDP Ax Γ ψ :=
  byContra (notE (weaken1 d) (.impI (weaken1 hyp0)))

def orIL {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d : NDP Ax Γ φ) : NDP Ax Γ (.or φ ψ) :=
  .impI (absurd (weaken1 d) hyp0)

def orIR {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d : NDP Ax Γ ψ) : NDP Ax Γ (.or φ ψ) :=
  .impI (weaken1 d)

def orE {Γ : List FOFormulaP} {φ ψ χ : FOFormulaP}
    (d : NDP Ax Γ (.or φ ψ)) (d1 : NDP Ax (φ :: Γ) χ) (d2 : NDP Ax (ψ :: Γ) χ) :
    NDP Ax Γ χ :=
  byCases (φ := φ) d1 (cut (.impE (weaken1 d) hyp0) (.impE (weaken1 (weaken1 (.impI d2))) hyp0))

def iffI {Γ : List FOFormulaP} {φ ψ : FOFormulaP}
    (d1 : NDP Ax Γ (.imp φ ψ)) (d2 : NDP Ax Γ (.imp ψ φ)) : NDP Ax Γ (.iff φ ψ) :=
  andI d1 d2

def iffEL {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d : NDP Ax Γ (.iff φ ψ)) :
    NDP Ax Γ (.imp φ ψ) :=
  andEL d

def iffER {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d : NDP Ax Γ (.iff φ ψ)) :
    NDP Ax Γ (.imp ψ φ) :=
  andER d

def iffRefl {Γ : List FOFormulaP} (φ : FOFormulaP) : NDP Ax Γ (.iff φ φ) :=
  iffI (id Γ φ) (id Γ φ)

def iffSymm {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (d : NDP Ax Γ (.iff φ ψ)) :
    NDP Ax Γ (.iff ψ φ) :=
  iffI (iffER d) (iffEL d)

def iffTrans {Γ : List FOFormulaP} {φ ψ χ : FOFormulaP}
    (d1 : NDP Ax Γ (.iff φ ψ)) (d2 : NDP Ax Γ (.iff ψ χ)) : NDP Ax Γ (.iff φ χ) :=
  iffI (.impI (.impE (weaken1 (iffEL d2)) (.impE (weaken1 (iffEL d1)) hyp0)))
    (.impI (.impE (weaken1 (iffER d1)) (.impE (weaken1 (iffER d2)) hyp0)))

def impCongr {Γ : List FOFormulaP} {φ₁ φ₂ ψ₁ ψ₂ : FOFormulaP}
    (h1 : NDP Ax Γ (.iff φ₁ φ₂)) (h2 : NDP Ax Γ (.iff ψ₁ ψ₂)) :
    NDP Ax Γ (.iff (.imp φ₁ ψ₁) (.imp φ₂ ψ₂)) :=
  iffI
    (.impI (.impI (.impE (weaken1 (weaken1 (iffEL h2)))
      (.impE hyp1 (.impE (weaken1 (weaken1 (iffER h1))) hyp0)))))
    (.impI (.impI (.impE (weaken1 (weaken1 (iffER h2)))
      (.impE hyp1 (.impE (weaken1 (weaken1 (iffEL h1))) hyp0)))))

def notCongr {Γ : List FOFormulaP} {φ ψ : FOFormulaP} (h : NDP Ax Γ (.iff φ ψ)) :
    NDP Ax Γ (.iff (.not φ) (.not ψ)) :=
  impCongr h (iffRefl .bot)

def allI_free {x : Nat} {Γ : List FOFormulaP} {φ : FOFormulaP}
    (hfr : ∀ ψ ∈ Γ, ψ.hasFree x = false) (d : NDP Ax Γ φ) : NDP Ax Γ (.all x φ) :=
  .allI (FOFormulaP.freshCtx_of_forall Γ hfr) d

def allCongr_nil {x : Nat} {φ ψ : FOFormulaP} (h : NDP Ax [] (.iff φ ψ)) :
    NDP Ax [] (.iff (.all x φ) (.all x ψ)) :=
  iffI
    (.allDist (.allI rfl (iffEL h)))
    (.allDist (.allI rfl (iffER h)))

def exI {x y : Nat} {Γ : List FOFormulaP} {φ : FOFormulaP}
    (hbx : φ.hasBound x = false) (hby : φ.hasBound y = false)
    (d : NDP Ax Γ (φ.subst x y)) : NDP Ax Γ (.ex x φ) := by
  refine notI ?_
  have h1 : NDP Ax (.all x (.not φ) :: Γ) (.not (φ.subst x y)) :=
    .allE (by simp [FOFormulaP.hasBound, FOFormulaP.not, hbx])
      (by simp [FOFormulaP.hasBound, FOFormulaP.not, hby]) hyp0
  exact notE h1 (weaken1 d)

def alphaRename_nil {x y : Nat} {φ : FOFormulaP}
    (hbx : φ.hasBound x = false) (huy : φ.usesVar y = false) :
    NDP Ax [] (.iff (.all x φ) (.all y (φ.subst x y))) := by
  have hyf : φ.hasFree y = false := FOFormulaP.hasFree_eq_false_of_usesVar huy
  have hby : φ.hasBound y = false := FOFormulaP.hasBound_eq_false_of_usesVar huy
  refine iffI (.impI ?_) (.impI ?_)
  · refine allI_free (fun ψ hψ => ?_) ?_
    · cases hψ with
      | head => simp [FOFormulaP.hasFree, hyf]
      | tail _ ht => cases ht
    · exact .allE hbx hby hyp0
  · refine allI_free (fun ψ hψ => ?_) ?_
    · cases hψ with
      | head =>
        by_cases hxy : x = y
        · subst hxy; simp [FOFormulaP.hasFree]
        · have huv := FOFormulaP.usesVar_subst_self hxy φ hbx
          simp [FOFormulaP.hasFree, FOFormulaP.hasFree_eq_false_of_usesVar huv]
      | tail _ ht => cases ht
    · have hb1 : (φ.subst x y).hasBound y = false := by
        rw [FOFormulaP.hasBound_subst]; exact hby
      have hb2 : (φ.subst x y).hasBound x = false := by
        rw [FOFormulaP.hasBound_subst]; exact hbx
      have h := NDP.allE hb1 hb2 (hyp0 (Ax := Ax) (Γ := []) (φ := .all y (φ.subst x y)))
      rwa [FOFormulaP.subst_subst_cancel φ huy] at h

def freshAlphaAux_iff {B' : Nat} :
    ∀ φ : FOFormulaP, φ.freshVar ≤ B' → NDP Ax [] (.iff φ (FOFormulaP.freshAlphaAux B' φ).1)
  | .bot, _ => iffRefl _
  | .eq _ _, _ => iffRefl _
  | .mem _ _, _ => iffRefl _
  | .pred _ _ _, _ => iffRefl _
  | .imp φ ψ, h => by
    simp only [FOFormulaP.freshVar, Nat.max_le] at h
    have h1 := freshAlphaAux_iff (B' := B') φ h.1
    have h2 := freshAlphaAux_iff (B' := (FOFormulaP.freshAlphaAux B' φ).2) ψ
      (Nat.le_trans h.2 (FOFormulaP.freshAlphaAux_mono B' φ))
    exact impCongr h1 h2
  | .all x φ, h => by
    simp only [FOFormulaP.freshVar, Nat.max_le] at h
    have hxB' : x < B' := h.1
    have h1 := freshAlphaAux_iff (B' := B' + 1) φ (Nat.le_trans h.2 (Nat.le_succ B'))
    have hc : NDP Ax [] (.iff (.all x φ) (.all x (FOFormulaP.freshAlphaAux (B' + 1) φ).1)) :=
      allCongr_nil h1
    have hbx : (FOFormulaP.freshAlphaAux (B' + 1) φ).1.hasBound x = false :=
      FOFormulaP.freshAlphaAux_hasBound_false (B' + 1) x φ (Nat.lt_succ_of_lt hxB')
    have hfB' : φ.hasFree B' = false :=
      FOFormulaP.hasFree_eq_false_of_usesVar (FOFormulaP.usesVar_of_ge_freshVar φ h.2)
    have huB' : (FOFormulaP.freshAlphaAux (B' + 1) φ).1.usesVar B' = false :=
      FOFormulaP.freshAlphaAux_usesVar_false (B' + 1) B' φ (Nat.lt_succ_self B') hfB'
    exact iffTrans hc (alphaRename_nil hbx huB')

def freshAlpha_iff (B : Nat) (φ : FOFormulaP) :
    NDP Ax [] (.iff φ (FOFormulaP.freshAlpha B φ)) :=
  freshAlphaAux_iff φ (Nat.le_max_right B φ.freshVar)

def allE_same_any {x : Nat} {Γ : List FOFormulaP} {φ : FOFormulaP}
    (d : NDP Ax Γ (.all x φ)) : NDP Ax Γ φ := by
  let B := max φ.freshVar (x + 1)
  have hxB : x < B := Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_max_right _ _)
  have hiff := freshAlpha_iff (Ax := Ax) B φ
  have h1 : NDP Ax Γ (.all x (FOFormulaP.freshAlpha B φ)) :=
    .impE (weakenNil (iffEL (allCongr_nil hiff))) d
  have hbx : (FOFormulaP.freshAlpha B φ).hasBound x = false :=
    FOFormulaP.freshAlpha_hasBound_false B x φ hxB
  have h2 : NDP Ax Γ ((FOFormulaP.freshAlpha B φ).subst x x) := .allE hbx hbx h1
  rw [FOFormulaP.subst_self] at h2
  exact .impE (weakenNil (iffER hiff)) h2

def exI_same {x : Nat} {Γ : List FOFormulaP} {φ : FOFormulaP}
    (d : NDP Ax Γ φ) : NDP Ax Γ (.ex x φ) :=
  notI (notE (allE_same_any hyp0) (weaken1 d))

def exE_free {x : Nat} {Γ : List FOFormulaP} {φ ψ : FOFormulaP}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree x = false) (hψ : ψ.hasFree x = false)
    (dex : NDP Ax Γ (.ex x φ)) (d : NDP Ax (φ :: Γ) ψ) : NDP Ax Γ ψ := by
  refine byContra ?_
  have hnot : NDP Ax (.not ψ :: Γ) (.all x (.not φ)) :=
    allI_free (fun χ hc => by
      cases hc with
      | head => simp [FOFormulaP.not, FOFormulaP.hasFree, hψ]
      | tail _ ht =>
        exact hΓ χ ht) (notI (notE (φ := ψ) hyp1 (.impE (weaken1 (weaken1 (.impI d))) hyp0)))
  exact notE (weaken1 dex) hnot

def vacQuant_free {x : Nat} {Γ : List FOFormulaP} {φ : FOFormulaP}
    (hf : φ.hasFree x = false) : NDP Ax Γ (.imp φ (.all x φ)) :=
  weakenNil (.impI (allI_free (fun χ hc => by
    cases hc with
    | head => exact hf
    | tail _ ht => nomatch ht) hyp0))

def eqSymm {Γ : List FOFormulaP} {x y : Nat} (h : NDP Ax Γ (.eq x y)) : NDP Ax Γ (.eq y x) :=
  .impE (.impE (.eqTrans x y x) h) (.eqRefl x)

def eqTrans' {Γ : List FOFormulaP} {x y z : Nat}
    (h1 : NDP Ax Γ (.eq x y)) (h2 : NDP Ax Γ (.eq y z)) : NDP Ax Γ (.eq x z) :=
  .impE (.impE (.eqTrans y x z) (eqSymm h1)) h2

def eqMemLE {Γ : List FOFormulaP} {x y z : Nat}
    (heq : NDP Ax Γ (.eq x y)) (hm : NDP Ax Γ (.mem x z)) : NDP Ax Γ (.mem y z) :=
  .impE (.impE (.eqMemL x y z) heq) hm

def eqMemRE {Γ : List FOFormulaP} {x y z : Nat}
    (heq : NDP Ax Γ (.eq x y)) (hm : NDP Ax Γ (.mem z x)) : NDP Ax Γ (.mem z y) :=
  .impE (.impE (.eqMemR x y z) heq) hm

def eqPredIffAux {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {p x y : Nat} (pfx : List Nat) :
    ∀ (rest : List Nat) (hok : 2 ≤ (pfx ++ rest).length),
      NDP Ax Γ (.imp (.eq x y) (.iff (.pred p (pfx ++ rest) hok)
        (.pred p (pfx ++ FOFormulaP.listSubst x y rest)
          (by
            rw [List.length_append, FOFormulaP.listSubst_length, ← List.length_append]
            exact hok))))
  | [], _ => by simp only [FOFormulaP.listSubst, List.append_nil]; exact .impI (iffRefl _)
  | a :: rest, hok => by
    have hok' : 2 ≤ ((pfx ++ [a]) ++ rest).length := by simpa [List.append_assoc] using hok
    have ih := eqPredIffAux (Ax := Ax) (Γ := Γ) (p := p) (x := x) (y := y) (pfx ++ [a]) rest hok'
    by_cases hax : a = x
    · subst hax
      simp only [FOFormulaP.listSubst_cons]
      have hok_y : 2 ≤ ((pfx ++ [y]) ++ rest).length := by
        simpa [List.append_assoc] using hok
      have ih_y := eqPredIffAux (Ax := Ax) (Γ := Γ) (p := p) (x := a) (y := y) (pfx ++
        [y]) rest hok_y
      have hidx : pfx.length < (pfx ++ a :: rest).length := by simp
      have hget : (pfx ++ a :: rest)[pfx.length]'hidx = a := by simp
      have hset1 : (pfx ++ a :: rest).set pfx.length y = pfx ++ y :: rest := by
        simp [List.set_append_right]
      have hidx2 : pfx.length < (pfx ++ y :: rest).length := by simp
      have hget2 : (pfx ++ y :: rest)[pfx.length]'hidx2 = y := by simp
      have hset2 : (pfx ++ y :: rest).set pfx.length a = pfx ++ a :: rest := by
        simp [List.set_append_right]
      have hoky1 : 2 ≤ (pfx ++ y :: rest).length := by simpa using hok
      have hoky2 : 2 ≤ (pfx ++ y :: FOFormulaP.listSubst a y rest).length := by
        simpa [FOFormulaP.listSubst_length] using hok
      have ih_y' : NDP Ax Γ ((FOFormulaP.eq a y).imp
          ((FOFormulaP.pred p (pfx ++ y :: rest) hoky1).iff
            (FOFormulaP.pred p (pfx ++ y :: FOFormulaP.listSubst a y rest) hoky2))) := by
        simpa [List.append_assoc] using ih_y
      refine .impI (iffTrans (ψ := FOFormulaP.pred p (pfx ++ y :: rest) hoky1) ?_ ?_)
      · refine iffI (.impI ?_) (.impI ?_)
        · have he := NDP.eqPred (Ax := Ax)
            (Γ := FOFormulaP.pred p (pfx ++ a :: rest) hok :: FOFormulaP.eq a y :: Γ)
            (p := p) (pfx ++ a :: rest) pfx.length y hidx hok
          rw [hget] at he
          simp only [hset1] at he
          exact .impE (.impE he hyp1) hyp0
        · have he := NDP.eqPred (Ax := Ax)
            (Γ := FOFormulaP.pred p (pfx ++ y :: rest) hoky1 :: FOFormulaP.eq a y :: Γ)
            (p := p) (pfx ++ y :: rest) pfx.length a hidx2 hoky1
          rw [hget2] at he
          simp only [hset2] at he
          exact .impE (.impE he (eqSymm hyp1)) hyp0
      · exact .impE (weaken1 ih_y') hyp0
    · simp only [FOFormulaP.listSubst_cons, ite_eq_right hax]
      simpa [List.append_assoc] using ih

def eqSubst_iff_nil {Ax : FOFormulaP → Prop} {x y : Nat} : ∀ (φ : FOFormulaP),
    φ.hasBound x = false → φ.hasBound y = false →
    NDP Ax [] (.imp (.eq x y) (.iff φ (φ.subst x y)))
  | .bot, _, _ => .impI (iffRefl _)
  | .eq a b, _, _ => by
    simp only [FOFormulaP.subst]
    by_cases ha : a = x <;> by_cases hb : b = x
    · subst ha hb; simp only []
      exact .impI (iffI (.impI (eqTrans' (eqSymm hyp1) (eqTrans' hyp0 hyp1)))
        (.impI (eqTrans' hyp1 (eqTrans' hyp0 (eqSymm hyp1)))))
    · subst ha; simp only [ite_eq_right hb]
      exact .impI (iffI (.impI (eqTrans' (eqSymm hyp1) hyp0)) (.impI (eqTrans' hyp1 hyp0)))
    · subst hb; simp only [ite_eq_right ha]
      exact .impI (iffI (.impI (eqTrans' hyp0 hyp1)) (.impI (eqTrans' hyp0 (eqSymm hyp1))))
    · simp only [ite_eq_right ha, ite_eq_right hb]; exact .impI (iffRefl _)
  | .mem a b, _, _ => by
    simp only [FOFormulaP.subst]
    by_cases ha : a = x <;> by_cases hb : b = x
    · subst ha hb; simp only []
      exact .impI (iffI (.impI (eqMemRE hyp1 (eqMemLE hyp1 hyp0)))
        (.impI (eqMemRE (eqSymm hyp1) (eqMemLE (eqSymm hyp1) hyp0))))
    · subst ha; simp only [ite_eq_right hb]
      exact .impI (iffI (.impI (eqMemLE hyp1 hyp0)) (.impI (eqMemLE (eqSymm hyp1) hyp0)))
    · subst hb; simp only [ite_eq_right ha]
      exact .impI (iffI (.impI (eqMemRE hyp1 hyp0)) (.impI (eqMemRE (eqSymm hyp1) hyp0)))
    · simp only [ite_eq_right ha, ite_eq_right hb]; exact .impI (iffRefl _)
  | .pred p xs hok, _, _ => by
    simpa [FOFormulaP.subst] using eqPredIffAux (Ax := Ax) (Γ := []) (p := p) (x := x) (y := y)
      [] xs hok
  | .imp φ ψ, hbx, hby => by
    simp only [FOFormulaP.hasBound, Bool.or_eq_false_iff] at hbx hby
    have ih1 := eqSubst_iff_nil (Ax := Ax) (x := x) (y := y) φ hbx.1 hby.1
    have ih2 := eqSubst_iff_nil (Ax := Ax) (x := x) (y := y) ψ hbx.2 hby.2
    exact .impI (impCongr (.impE (weaken1 ih1) hyp0) (.impE (weaken1 ih2) hyp0))
  | .all w φ, hbx, hby => by
    simp only [FOFormulaP.hasBound, Bool.or_eq_false_iff, FOFormulaP.natEq_eq_false_iff] at hbx hby
    have hwx : w ≠ x := Ne.symm hbx.1
    have hwy : w ≠ y := Ne.symm hby.1
    have ih := eqSubst_iff_nil (Ax := Ax) (x := x) (y := y) φ hbx.2 hby.2
    simp only [FOFormulaP.subst, ite_eq_right hwx]
    have hEqFree : (FOFormulaP.eq x y).hasFree w = false := by
      simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' hwx,
        FOFormulaP.natEq_false_of_ne' hwy]
    have hfw : ∀ χ ∈ [FOFormulaP.eq x y], χ.hasFree w = false := fun χ hχ => by
      cases hχ with
      | head => exact hEqFree
      | tail _ ht => cases ht
    have hiff : NDP Ax [FOFormulaP.eq x y] (.iff φ (φ.subst x y)) :=
      .impE (weaken1 ih) hyp0
    refine .impI (iffI (.impI ?_) (.impI ?_))
    · refine allI_free (fun χ hχ => ?_) ?_
      · cases hχ with
        | head => simp [FOFormulaP.hasFree]
        | tail _ ht => exact hfw χ ht
      · exact .impE (weaken1 (iffEL hiff)) (allE_same_any hyp0)
    · refine allI_free (fun χ hχ => ?_) ?_
      · cases hχ with
        | head => simp [FOFormulaP.hasFree]
        | tail _ ht => exact hfw χ ht
      · exact .impE (weaken1 (iffER hiff)) (allE_same_any hyp0)

def eqSubst {Γ : List FOFormulaP} {x y : Nat} {φ : FOFormulaP}
    (hbx : φ.hasBound x = false) (hby : φ.hasBound y = false)
    (he : NDP Ax Γ (.eq x y)) (hφ : NDP Ax Γ φ) : NDP Ax Γ (φ.subst x y) :=
  .impE (iffEL (.impE (weakenNil (eqSubst_iff_nil φ hbx hby)) he)) hφ

def eqSubstRev {Γ : List FOFormulaP} {x y : Nat} {φ : FOFormulaP}
    (hbx : φ.hasBound x = false) (hby : φ.hasBound y = false)
    (he : NDP Ax Γ (.eq x y)) (hφ : NDP Ax Γ (φ.subst x y)) : NDP Ax Γ φ :=
  .impE (iffER (.impE (weakenNil (eqSubst_iff_nil φ hbx hby)) he)) hφ

end Derived
end NDP

end OpenTuring.Theory.ZF.ORear.Internal.Hull
