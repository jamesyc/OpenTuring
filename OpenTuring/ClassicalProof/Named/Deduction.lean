module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
public import OpenTuring.ClassicalProof.Named.Syntax

/-! Derived quantifier, congruence and hypothesis rules for named natural deduction. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Named.ND

variable {Ax : FOFormula → Prop}

/-- Unrestricted universal instantiation via equality (`x` need not be non-bound in `φ`!). -/
theorem allE_via_eq {Γ : List FOFormula} {x y : Nat} {φ ψ : FOFormula}
    (heq : ND Ax [] (.imp (.eq x y) (.iff φ ψ)))
    (hψ : ψ.hasFree x = false)
    (h : ND Ax Γ (.all x φ)) : ND Ax Γ ψ := by
  have h1 : ND Ax [.all x φ] ψ :=
    exE_free
      (fun χ hχ => by
        cases hχ with
        | head => simp [FOFormula.hasFree]
        | tail _ ht => cases ht)
      hψ
      (b7 x y)
      (.impE (iffEL (.impE (weakenNil heq) hyp0)) (allE_same_any hyp1))
  exact .impE (weakenNil (.impI h1)) h

/-- Unrestricted existential introduction via equality (`x` need not be non-bound in `φ`!). -/
theorem exI_via_eq {Γ : List FOFormula} {x y : Nat} {φ ψ : FOFormula}
    (heq : ND Ax [] (.imp (.eq x y) (.iff φ ψ)))
    (hψ : ψ.hasFree x = false)
    (h : ND Ax Γ ψ) : ND Ax Γ (.ex x φ) := by
  refine notI (notE ?_ (weaken1 h))
  exact allE_via_eq (.impI (notCongr (.impE (weaken1 heq) hyp0)))
    (by simp [FOFormula.hasFree, hψ]) hyp0

/-- General `allE` when `x` may equal `y` (dispatches to `allE_same_any` or `allE_via_eq`). -/
theorem allE_any {Γ : List FOFormula} {x y : Nat} {φ ψ : FOFormula}
    (heq : ND Ax [] (.imp (.eq x y) (.iff φ ψ)))
    (hψ : x = y → φ = ψ)
    (hψ_ne : x ≠ y → ψ.hasFree x = false)
    (h : ND Ax Γ (.all x φ)) : ND Ax Γ ψ := by
  if hxy : x = y then
    rw [← hψ hxy]; exact allE_same_any h
  else
    exact allE_via_eq heq (hψ_ne hxy) h

theorem exI_any {Γ : List FOFormula} {x y : Nat} {φ ψ : FOFormula}
    (heq : ND Ax [] (.imp (.eq x y) (.iff φ ψ)))
    (hψ : x = y → φ = ψ)
    (hψ_ne : x ≠ y → ψ.hasFree x = false)
    (h : ND Ax Γ ψ) : ND Ax Γ (.ex x φ) := by
  if hxy : x = y then
    rw [← hψ hxy] at h; exact exI_same h
  else
    exact exI_via_eq heq (hψ_ne hxy) h

theorem hyp4 {Γ : List FOFormula} {a b c d φ : FOFormula} : ND Ax (a :: b :: c :: d :: φ :: Γ) φ :=
  weaken1 hyp3

theorem allCongr_free {Γ : List FOFormula} {x : Nat} {φ ψ : FOFormula}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree x = false) (h : ND Ax Γ (.iff φ ψ)) :
    ND Ax Γ (.iff (.all x φ) (.all x ψ)) :=
  allCongr (allI_free hΓ h)

theorem exCongr_free {Γ : List FOFormula} {x : Nat} {φ ψ : FOFormula}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree x = false) (h : ND Ax Γ (.iff φ ψ)) :
    ND Ax Γ (.iff (.ex x φ) (.ex x ψ)) :=
  exCongr (allI_free hΓ h)

theorem andCongr {Γ : List FOFormula} {φ₁ φ₂ ψ₁ ψ₂ : FOFormula}
    (h1 : ND Ax Γ (.iff φ₁ φ₂)) (h2 : ND Ax Γ (.iff ψ₁ ψ₂)) :
    ND Ax Γ (.iff (.and φ₁ ψ₁) (.and φ₂ ψ₂)) :=
  notCongr (impCongr h1 (notCongr h2))

theorem orCongr {Γ : List FOFormula} {φ₁ φ₂ ψ₁ ψ₂ : FOFormula}
    (h1 : ND Ax Γ (.iff φ₁ φ₂)) (h2 : ND Ax Γ (.iff ψ₁ ψ₂)) :
    ND Ax Γ (.iff (.or φ₁ ψ₁) (.or φ₂ ψ₂)) :=
  impCongr (notCongr h1) h2

theorem iffCongr {Γ : List FOFormula} {φ₁ φ₂ ψ₁ ψ₂ : FOFormula}
    (h1 : ND Ax Γ (.iff φ₁ φ₂)) (h2 : ND Ax Γ (.iff ψ₁ ψ₂)) :
    ND Ax Γ (.iff (.iff φ₁ ψ₁) (.iff φ₂ ψ₂)) :=
  andCongr (impCongr h1 h2) (impCongr h2 h1)

theorem eq_congr_iff {Γ : List FOFormula} {a₁ a₂ b₁ b₂ : Nat}
    (ha : ND Ax Γ (.eq a₁ a₂)) (hb : ND Ax Γ (.eq b₁ b₂)) :
    ND Ax Γ (.iff (.eq a₁ b₁) (.eq a₂ b₂)) :=
  iffI (.impI (eqTrans' (eqSymm (weaken1 ha)) (eqTrans' hyp0 (weaken1 hb))))
       (.impI (eqTrans' (weaken1 ha) (eqTrans' hyp0 (eqSymm (weaken1 hb)))))

theorem mem_congr_iff {Γ : List FOFormula} {a₁ a₂ b₁ b₂ : Nat}
    (ha : ND Ax Γ (.eq a₁ a₂)) (hb : ND Ax Γ (.eq b₁ b₂)) :
    ND Ax Γ (.iff (.mem a₁ b₁) (.mem a₂ b₂)) :=
  iffI (.impI (eqMemRE (weaken1 hb) (eqMemLE (weaken1 ha) hyp0)))
       (.impI (eqMemRE (eqSymm (weaken1 hb)) (eqMemLE (eqSymm (weaken1 ha)) hyp0)))

theorem allRename {Γ : List FOFormula} {u u' : Nat} {φ φ' : FOFormula}
    (heq : ND Ax [] (.imp (.eq u u') (.iff φ φ')))
    (hΓ : ∀ χ ∈ Γ, χ.hasFree u' = false) (hφ' : φ'.hasFree u = false)
    (h : ND Ax Γ (.all u φ)) : ND Ax Γ (.all u' φ') :=
  allI_free hΓ (allE_via_eq heq hφ' h)

theorem exRename {Γ : List FOFormula} {v v' : Nat} {φ φ' : FOFormula}
    (heq : ND Ax [] (.imp (.eq v' v) (.iff φ' φ)))
    (hΓ : ∀ χ ∈ Γ, χ.hasFree v = false) (hfr : (FOFormula.ex v' φ').hasFree v = false)
    (hφ : φ.hasFree v' = false)
    (h : ND Ax Γ (.ex v φ)) : ND Ax Γ (.ex v' φ') :=
  exE_free hΓ hfr h (exI_via_eq heq hφ hyp0)

theorem hyp5 {Γ : List FOFormula} {a b c d e φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: φ :: Γ) φ :=
  weaken1 hyp4

theorem hyp6 {Γ : List FOFormula} {a b c d e f φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: f :: φ :: Γ) φ :=
  weaken1 hyp5

theorem hyp7 {Γ : List FOFormula} {a b c d e f g φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: f :: g :: φ :: Γ) φ :=
  weaken1 hyp6

/-- Weaken under the head hypothesis. -/
theorem weakenUnder {Γ : List FOFormula} {ψ χ φ : FOFormula} (d : ND Ax (ψ :: Γ) φ) :
    ND Ax (ψ :: χ :: Γ) φ :=
  .weaken (fun _ h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ ht => exact List.Mem.tail _ (List.Mem.tail _ ht)) d

theorem hyp8 {Γ : List FOFormula} {a b c d e f g h φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: f :: g :: h :: φ :: Γ) φ :=
  weaken1 hyp7

theorem hyp9 {Γ : List FOFormula} {a b c d e f g h i φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: f :: g :: h :: i :: φ :: Γ) φ :=
  weaken1 hyp8

theorem hyp10 {Γ : List FOFormula} {a b c d e f g h i j φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: φ :: Γ) φ :=
  weaken1 hyp9

theorem hyp11 {Γ : List FOFormula} {a b c d e f g h i j l φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: l :: φ :: Γ) φ :=
  weaken1 hyp10

theorem hyp12 {Γ : List FOFormula} {a b c d e f g h i j l m φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: l :: m :: φ :: Γ) φ :=
  weaken1 hyp11

theorem hyp13 {Γ : List FOFormula} {a b c d e f g h i j l m n φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: l :: m :: n :: φ :: Γ) φ :=
  weaken1 hyp12

end OpenTuring.ClassicalProof.Named.ND
