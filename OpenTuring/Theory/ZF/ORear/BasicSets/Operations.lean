module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
public import OpenTuring.Theory.ZF.ORear.ToZF.Interfaces
public import OpenTuring.Theory.ZF.ORear.Internal.Hull.PredicateSchemas
public import OpenTuring.Theory.ZF.ORear.Hull.Schema.Erasure

/-!
# Foundation-Free Basic Set Theory in `ND ZFAx`, Part 1 (`ZFBasicSets1`)

Generic `ND` helpers (instantiation, `∃`-congruence, alpha-renaming, vacuous quantifiers,
substitution commutation) and general-position Extensionality (`extStmt : ExtStmt`) and
Replacement (`repStmt : RepStmt`) derived from O'Rear's raw `ZFAx.ext` / `ZFAx.rep`.
Constructive: `#print axioms` ⊆ `[propext, Quot.sound]`.
-/

@[expose] public section


namespace OpenTuring.Theory.ZF.ORear

open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.ORear


/-! ## 0. Generic Helpers -/

section Helpers

variable {Ax : FOFormula → Prop}

theorem ndInst {Γ : List FOFormula} {x y : Nat} {φ : FOFormula}
    (hbx : φ.hasBound x = false) (hby : φ.hasBound y = false) (h : ND Ax [] φ) :
    ND Ax Γ (φ.subst x y) :=
  ND.weakenNil (.allE hbx hby (.allI (fun _ hm => nomatch hm) h))

theorem ndIffMP {Γ : List FOFormula} {φ ψ : FOFormula}
    (h : ND Ax Γ (.iff φ ψ)) (d : ND Ax Γ φ) : ND Ax Γ ψ :=
  .impE (ND.iffEL h) d

theorem ndIffMPR {Γ : List FOFormula} {φ ψ : FOFormula}
    (h : ND Ax Γ (.iff φ ψ)) (d : ND Ax Γ ψ) : ND Ax Γ φ :=
  .impE (ND.iffER h) d

theorem exCongrNil {x : Nat} {φ ψ : FOFormula} (h : ND Ax [] (.iff φ ψ)) :
    ND Ax [] (.iff (.ex x φ) (.ex x ψ)) :=
  ND.notCongr (ND.allCongr_nil (ND.notCongr h))

theorem andCongrG {Γ : List FOFormula} {φ₁ φ₂ ψ₁ ψ₂ : FOFormula}
    (h1 : ND Ax Γ (.iff φ₁ φ₂)) (h2 : ND Ax Γ (.iff ψ₁ ψ₂)) :
    ND Ax Γ (.iff (.and φ₁ ψ₁) (.and φ₂ ψ₂)) :=
  ND.notCongr (ND.impCongr h1 (ND.notCongr h2))

theorem iffCongrG {Γ : List FOFormula} {φ₁ φ₂ ψ₁ ψ₂ : FOFormula}
    (h1 : ND Ax Γ (.iff φ₁ φ₂)) (h2 : ND Ax Γ (.iff ψ₁ ψ₂)) :
    ND Ax Γ (.iff (.iff φ₁ ψ₁) (.iff φ₂ ψ₂)) :=
  andCongrG (ND.impCongr h1 h2) (ND.impCongr h2 h1)

theorem orCongrG {Γ : List FOFormula} {φ₁ φ₂ ψ₁ ψ₂ : FOFormula}
    (h1 : ND Ax Γ (.iff φ₁ φ₂)) (h2 : ND Ax Γ (.iff ψ₁ ψ₂)) :
    ND Ax Γ (.iff (.or φ₁ ψ₁) (.or φ₂ ψ₂)) :=
  ND.impCongr (ND.notCongr h1) h2

theorem exAlphaNil {x y : Nat} {φ : FOFormula}
    (hbx : φ.hasBound x = false) (hy : φ.usesVar y = false) :
    ND Ax [] (.iff (.ex x φ) (.ex y (φ.subst x y))) := by
  have hbx' : (FOFormula.not φ).hasBound x = false := by
    simp only [FOFormula.hasBound, hbx, Bool.or_false]
  have hy' : (FOFormula.not φ).usesVar y = false := by
    simp only [FOFormula.usesVar, hy, Bool.or_false]
  exact ND.notCongr (ND.alphaRename_nil (Ax := Ax) hbx' hy')

theorem allVacIff {Γ : List FOFormula} {x : Nat} {φ : FOFormula} (hf : φ.hasFree x = false) :
    ND Ax Γ (.iff (.all x φ) φ) :=
  ND.iffI (.impI (ND.allE_same_any ND.hyp0)) (ND.vacQuant_free hf)

theorem allMonoNil {x : Nat} {φ ψ : FOFormula} (h : ND Ax [] (.imp φ ψ)) :
    ND Ax [] (.imp (.all x φ) (.all x ψ)) :=
  .impE .allDist (.allI (fun _ hm => nomatch hm) h)

theorem exMonoNil {x : Nat} {φ ψ : FOFormula} (h : ND Ax [] (.imp φ ψ)) :
    ND Ax [] (.imp (.ex x φ) (.ex x ψ)) :=
  ND.impI (ND.notI (ND.notE (ND.weaken1 ND.hyp0)
    (.impE (ND.weakenNil (allMonoNil (x := x) (ND.impI (ND.notI
      (ND.notE (ND.weaken1 ND.hyp0) (.impE (ND.weakenNil h) ND.hyp0)))))) ND.hyp0)))

end Helpers

/-! ## 1. Substitution Commutation -/

theorem subst_comm {x y u v : Nat} (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) :
    ∀ φ : FOFormula, (φ.subst x y).subst u v = (φ.subst u v).subst x y := by
  intro φ
  have h := Internal.Hull.subst_comm hxu hxv hyu (Internal.Hull.toFormulaP φ)
  simpa only [Internal.Hull.toFormulaP_subst, Internal.Hull.FOFormulaP.erase_toFormulaP]
    using congrArg Internal.Hull.FOFormulaP.erase h

/-! ## 2. General-Position Extensionality -/

/-- `(∀ z, z ∈ a ↔ z ∈ b) → a = b`. -/
def extShape (a b z : Nat) : FOFormula := .imp (.all z (.iff (.mem z a) (.mem z b))) (.eq a b)

theorem extShape_raw : extShape 0 1 2 = foAxExt := rfl

theorem extShape_hasBound (a b z v : Nat) : (extShape a b z).hasBound v = natEq v z := by
  simp [extShape, FOFormula.hasBound, FOFormula.iff, FOFormula.and, FOFormula.not]

theorem extShape_subst (a b z u v : Nat) (hzu : z ≠ u) :
    (extShape a b z).subst u v =
      extShape (if a = u then v else a) (if b = u then v else b) z := by
  simp [extShape, FOFormula.subst, FOFormula.iff, FOFormula.and, FOFormula.not, hzu]

theorem extShape_alpha {Ax : FOFormula → Prop} {a b z z' : Nat}
    (hza : z ≠ a) (hzb : z ≠ b) (hz'a : z' ≠ a) (hz'b : z' ≠ b) :
    ND Ax [] (.iff (extShape a b z) (extShape a b z')) := by
  by_cases hzz : z = z'
  · subst hzz; exact ND.iffRefl _
  · have hbx : (FOFormula.iff (.mem z a) (.mem z b)).hasBound z = false := by
      simp [FOFormula.hasBound]
    have hy : (FOFormula.iff (.mem z a) (.mem z b)).usesVar z' = false := by
      simp [FOFormula.usesVar, natEq,
        Ne.symm hzz, hz'a, hz'b]
    have h := ND.alphaRename_nil (Ax := Ax) hbx hy
    have hs : (FOFormula.iff (.mem z a) (.mem z b)).subst z z' =
        FOFormula.iff (.mem z' a) (.mem z' b) := by
      simp [FOFormula.subst, FOFormula.iff, FOFormula.and, FOFormula.not, Ne.symm hza, Ne.symm hzb]
    rw [hs] at h
    exact ND.impCongr h (ND.iffRefl _)

theorem extStmt : ExtStmt := by
  intro Γ a b z hza hzb
  let T := max (max a b) (max z 2) + 1
  have hT2 : 2 < T := by omega
  have hTa : a < T := by omega
  have hTb : b < T := by omega
  have hTz : z < T := by omega
  have h0 : ND ZFAx [] (extShape 0 1 2) := extShape_raw ▸ ND.ax ZFAx.ext
  have h1 : ND ZFAx [] (extShape 0 1 T) :=
    ndIffMP (extShape_alpha (by decide) (by decide) (by omega) (by omega)) h0
  have h2 : ND ZFAx [] (extShape (T + 1) 1 T) := by
    have h := ndInst (Γ := []) (x := 0) (y := T + 1)
      (by rw [extShape_hasBound]; exact natEq_false_of_ne (by omega))
      (by rw [extShape_hasBound]; exact natEq_false_of_ne (by omega)) h1
    rw [extShape_subst _ _ _ _ _ (by omega)] at h
    simpa using h
  have h3 : ND ZFAx [] (extShape (T + 1) (T + 2) T) := by
    have h := ndInst (Γ := []) (x := 1) (y := T + 2)
      (by rw [extShape_hasBound]; exact natEq_false_of_ne (by omega))
      (by rw [extShape_hasBound]; exact natEq_false_of_ne (by omega)) h2
    rw [extShape_subst _ _ _ _ _ (by omega)] at h
    have e1 : (if T + 1 = 1 then T + 2 else T + 1) = T + 1 := ite_eq_right (by omega)
    rw [e1] at h
    simpa using h
  have h4 : ND ZFAx [] (extShape a (T + 2) T) := by
    have h := ndInst (Γ := []) (x := T + 1) (y := a)
      (by rw [extShape_hasBound]; exact natEq_false_of_ne (by omega))
      (by rw [extShape_hasBound]; exact natEq_false_of_ne (by omega)) h3
    rw [extShape_subst _ _ _ _ _ (by omega)] at h
    have e2 : (if T + 2 = T + 1 then a else T + 2) = T + 2 := ite_eq_right (by omega)
    rw [ite_eq_left rfl, e2] at h
    exact h
  have h5 : ND ZFAx [] (extShape a b T) := by
    have h := ndInst (Γ := []) (x := T + 2) (y := b)
      (by rw [extShape_hasBound]; exact natEq_false_of_ne (by omega))
      (by rw [extShape_hasBound]; exact natEq_false_of_ne (by omega)) h4
    rw [extShape_subst _ _ _ _ _ (by omega)] at h
    have e3 : (if a = T + 2 then b else a) = a := ite_eq_right (by omega)
    rw [e3, ite_eq_left rfl] at h
    exact h
  have h6 : ND ZFAx [] (extShape a b z) :=
    ndIffMP (extShape_alpha (by omega) (by omega) hza hzb) h5
  exact ND.weakenNil h6

/-! ## 3. General-Position Replacement -/

/-- `(∀ x ∃ y ∀ z (R → z = y)) → ∃ b ∀ z (z ∈ b ↔ ∃ x (x ∈ a ∧ R))`. -/
def repShape (a b x y z : Nat) (R : FOFormula) : FOFormula :=
  .imp (.all x (.ex y (.all z (.imp R (.eq z y)))))
    (.ex b (.all z (.iff (.mem z b) (.ex x (.and (.mem x a) R)))))

theorem repShape_subst (a b x y z u v : Nat) (R : FOFormula)
    (hbu : b ≠ u) (hxu : x ≠ u) (hyu : y ≠ u) (hzu : z ≠ u) :
    (repShape a b x y z R).subst u v =
      repShape (if a = u then v else a) b x y z (R.subst u v) := by
  simp [repShape, FOFormula.subst, FOFormula.iff, FOFormula.and, FOFormula.not, FOFormula.ex,
    hbu, hxu, hyu, hzu]

theorem repShape_hasBound (a b x y z v : Nat) (R : FOFormula) :
    (repShape a b x y z R).hasBound v =
      (natEq v x || natEq v y || natEq v z || natEq v b || R.hasBound v) := by
  simp only [repShape, FOFormula.hasBound, FOFormula.iff, FOFormula.and, FOFormula.not,
    FOFormula.ex, Bool.or_false]
  cases natEq v x <;> cases natEq v y <;> cases natEq v z <;> cases natEq v b <;>
    cases R.hasBound v <;> rfl

theorem repShape_usesVar_false (a b x y z v : Nat) (R : FOFormula)
    (ha : v ≠ a) (hb : v ≠ b) (hx : v ≠ x) (hy : v ≠ y) (hz : v ≠ z) (hR : R.usesVar v = false) :
    (repShape a b x y z R).usesVar v = false := by
  simp [repShape, FOFormula.usesVar, FOFormula.iff, FOFormula.and, FOFormula.not, FOFormula.ex,
    natEq, ha, hb, hx, hy, hz, hR]

theorem repShape_congr {Ax : FOFormula → Prop} (a b x y z : Nat) {R R' : FOFormula}
    (h : ND Ax [] (.iff R R')) :
    ND Ax [] (.iff (repShape a b x y z R) (repShape a b x y z R')) :=
  ND.impCongr
    (ND.allCongr_nil (exCongrNil (ND.allCongr_nil (ND.impCongr h (ND.iffRefl _)))))
    (exCongrNil (ND.allCongr_nil (iffCongrG (ND.iffRefl _)
      (exCongrNil (andCongrG (ND.iffRefl _) h)))))

/-- The raw axiom formula in the `ψ`-slot used by `rep_core`. -/
def repPsi (R : FOFormula) (x z : Nat) : FOFormula := (R.subst x 3).subst z 2

theorem rep_core (a b x y z : Nat) (R : FOFormula)
    (ha : 4 ≤ a) (hb : 4 ≤ b) (hx : 4 ≤ x) (hy : 4 ≤ y) (hz : 4 ≤ z)
    (hab : a ≠ b) (hax : a ≠ x) (_hay : a ≠ y) (haz : a ≠ z) (_hbx : b ≠ x) (_hby : b ≠ y)
    (hbz : b ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hR0 : R.usesVar 0 = false) (hR1 : R.usesVar 1 = false) (hR2 : R.usesVar 2 = false)
    (hR3 : R.usesVar 3 = false) (hRb : R.usesVar b = false) (hRy : R.usesVar y = false)
    (hRbx : R.hasBound x = false) (hRbz : R.hasBound z = false) (hRba : R.hasBound a = false) :
    ND ZFAx [] (repShape a b x y z R) := by
  apply Internal.Hull.NDP.retract
  exact Internal.Hull.rep_core a b x y z (Internal.Hull.toFormulaP R) ha hb hx hy hz
    hab hax _hay haz _hbx _hby hbz hxy hxz hyz
    (by simpa) (by simpa) (by simpa) (by simpa) (by simpa) (by simpa)
    (by simpa) (by simpa) (by simpa)

/-- Specialize schematic Replacement to the caller's ordinary relation. -/
theorem repStmt : RepStmt := by
  intro Γ a b x y z R hab hax hay haz hbx hby hbz hxy hxz hyz hRb hRy hRbx hRbz
  apply Internal.Hull.NDP.retract
  exact Internal.Hull.repStmt _ a b x y z (Internal.Hull.toFormulaP R)
    hab hax hay haz hbx hby hbz hxy hxz hyz (by simpa) (by simpa) (by simpa) (by simpa)

end OpenTuring.Theory.ZF.ORear
