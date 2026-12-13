/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Named.Formula

/-! Natural deduction over named membership formulas with an arbitrary axiom predicate. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Named

/-- Constructive first-order natural deduction with equality over an axiom set `Ax`. -/
inductive ND (Ax : FOFormula → Prop) : List FOFormula → FOFormula → Prop where
  | ax {Γ φ} : Ax φ → ND Ax Γ φ
  | hyp {Γ φ} : φ ∈ Γ → ND Ax Γ φ
  | weaken {Γ Δ φ} : (∀ ψ, ψ ∈ Γ → ψ ∈ Δ) → ND Ax Γ φ → ND Ax Δ φ
  | impI {Γ φ ψ} : ND Ax (φ :: Γ) ψ → ND Ax Γ (.imp φ ψ)
  | impE {Γ φ ψ} : ND Ax Γ (.imp φ ψ) → ND Ax Γ φ → ND Ax Γ ψ
  | efq {Γ φ} : ND Ax Γ (.imp .bot φ)
  | dne {Γ φ} : ND Ax Γ (.imp (.not (.not φ)) φ)
  | allI {Γ x φ} : (∀ ψ ∈ Γ, ψ.usesVar x = false) → ND Ax Γ φ → ND Ax Γ (.all x φ)
  | allE {Γ x y φ} : φ.hasBound x = false → φ.hasBound y = false →
      ND Ax Γ (.all x φ) → ND Ax Γ (φ.subst x y)
  | allDist {Γ x φ ψ} : ND Ax Γ (.imp (.all x (.imp φ ψ)) (.imp (.all x φ) (.all x ψ)))
  | eqRefl {Γ} (x : Nat) : ND Ax Γ (.eq x x)
  | eqTrans {Γ} (x y z : Nat) : ND Ax Γ (.imp (.eq x y) (.imp (.eq x z) (.eq y z)))
  | eqMemL {Γ} (x y z : Nat) : ND Ax Γ (.imp (.eq x y) (.imp (.mem x z) (.mem y z)))
  | eqMemR {Γ} (x y z : Nat) : ND Ax Γ (.imp (.eq x y) (.imp (.mem z x) (.mem z y)))

namespace ND

variable {Ax : FOFormula → Prop}

/-! ### Structural & Propositional Derived Rules -/

theorem weaken1 {Γ : List FOFormula} {ψ φ : FOFormula} (d : ND Ax Γ φ) :
    ND Ax (ψ :: Γ) φ :=
  .weaken (fun _ h => List.Mem.tail _ h) d

theorem weakenNil {Γ : List FOFormula} {φ : FOFormula} (d : ND Ax [] φ) :
    ND Ax Γ φ :=
  .weaken (fun _ h => by cases h) d

theorem hyp0 {Γ : List FOFormula} {φ : FOFormula} : ND Ax (φ :: Γ) φ :=
  .hyp (List.Mem.head _)

theorem hyp1 {Γ : List FOFormula} {a φ : FOFormula} : ND Ax (a :: φ :: Γ) φ :=
  .hyp (List.Mem.tail _ (List.Mem.head _))

theorem hyp2 {Γ : List FOFormula} {a b φ : FOFormula} : ND Ax (a :: b :: φ :: Γ) φ :=
  .hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

theorem cut {Γ : List FOFormula} {φ ψ : FOFormula}
    (d1 : ND Ax Γ φ) (d2 : ND Ax (φ :: Γ) ψ) : ND Ax Γ ψ :=
  .impE (.impI d2) d1

theorem id {Γ : List FOFormula} (φ : FOFormula) : ND Ax Γ (.imp φ φ) :=
  .impI hyp0

theorem efqE {Γ : List FOFormula} {φ : FOFormula} (d : ND Ax Γ .bot) : ND Ax Γ φ :=
  .impE .efq d

theorem dneE {Γ : List FOFormula} {φ : FOFormula} (d : ND Ax Γ (.not (.not φ))) : ND Ax Γ φ :=
  .impE .dne d

theorem notI {Γ : List FOFormula} {φ : FOFormula} (d : ND Ax (φ :: Γ) .bot) : ND Ax Γ (.not φ) :=
  .impI d

theorem notE {Γ : List FOFormula} {φ : FOFormula} (dn : ND Ax Γ (.not φ)) (d : ND Ax Γ φ) :
    ND Ax Γ .bot :=
  .impE dn d

theorem absurd {Γ : List FOFormula} {φ ψ : FOFormula} (d : ND Ax Γ φ) (dn : ND Ax Γ (.not φ)) :
    ND Ax Γ ψ :=
  efqE (notE dn d)

theorem byContra {Γ : List FOFormula} {φ : FOFormula} (d : ND Ax ((.not φ) :: Γ) .bot) :
    ND Ax Γ φ :=
  dneE (.impI d)

theorem impTrans {Γ : List FOFormula} {φ ψ χ : FOFormula}
    (h1 : ND Ax Γ (.imp φ ψ)) (h2 : ND Ax Γ (.imp ψ χ)) : ND Ax Γ (.imp φ χ) :=
  .impI (.impE (weaken1 h2) (.impE (weaken1 h1) hyp0))

theorem andI {Γ : List FOFormula} {φ ψ : FOFormula} (d1 : ND Ax Γ φ) (d2 : ND Ax Γ ψ) :
    ND Ax Γ (.and φ ψ) :=
  notI (notE (.impE hyp0 (weaken1 d1)) (weaken1 d2))

theorem andEL {Γ : List FOFormula} {φ ψ : FOFormula} (d : ND Ax Γ (.and φ ψ)) : ND Ax Γ φ :=
  byContra (notE (weaken1 d) (.impI (absurd hyp0 hyp1)))

theorem andER {Γ : List FOFormula} {φ ψ : FOFormula} (d : ND Ax Γ (.and φ ψ)) : ND Ax Γ ψ :=
  byContra (notE (weaken1 d) (.impI hyp1))

theorem orIL {Γ : List FOFormula} {φ ψ : FOFormula} (d : ND Ax Γ φ) : ND Ax Γ (.or φ ψ) :=
  .impI (absurd (weaken1 d) hyp0)

theorem orIR {Γ : List FOFormula} {φ ψ : FOFormula} (d : ND Ax Γ ψ) : ND Ax Γ (.or φ ψ) :=
  .impI (weaken1 d)

theorem orE {Γ : List FOFormula} {φ ψ χ : FOFormula}
    (dor : ND Ax Γ (.or φ ψ)) (d1 : ND Ax (φ :: Γ) χ) (d2 : ND Ax (ψ :: Γ) χ) : ND Ax Γ χ :=
  byContra (notE hyp0
    (cut (.impE (weaken1 dor) (notI (notE hyp1 (.weaken (fun _ h => by
      cases h with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (List.Mem.tail _ ht)) d1))))
      (.weaken (fun _ h => by
        cases h with
        | head => exact List.Mem.head _
        | tail _ ht => exact List.Mem.tail _ (List.Mem.tail _ ht)) d2)))

theorem iffI {Γ : List FOFormula} {φ ψ : FOFormula}
    (d1 : ND Ax Γ (.imp φ ψ)) (d2 : ND Ax Γ (.imp ψ φ)) : ND Ax Γ (.iff φ ψ) :=
  andI d1 d2

theorem iffEL {Γ : List FOFormula} {φ ψ : FOFormula} (d : ND Ax Γ (.iff φ ψ)) :
    ND Ax Γ (.imp φ ψ) :=
  andEL d

theorem iffER {Γ : List FOFormula} {φ ψ : FOFormula} (d : ND Ax Γ (.iff φ ψ)) :
    ND Ax Γ (.imp ψ φ) :=
  andER d

theorem iffRefl {Γ : List FOFormula} (φ : FOFormula) : ND Ax Γ (.iff φ φ) :=
  iffI (id φ) (id φ)

theorem iffTrans {Γ : List FOFormula} {φ ψ χ : FOFormula}
    (d1 : ND Ax Γ (.iff φ ψ)) (d2 : ND Ax Γ (.iff ψ χ)) : ND Ax Γ (.iff φ χ) :=
  iffI (impTrans (iffEL d1) (iffEL d2)) (impTrans (iffER d2) (iffER d1))

theorem impCongr {Γ : List FOFormula} {φ₁ φ₂ ψ₁ ψ₂ : FOFormula}
    (h1 : ND Ax Γ (.iff φ₁ φ₂)) (h2 : ND Ax Γ (.iff ψ₁ ψ₂)) :
    ND Ax Γ (.iff (.imp φ₁ ψ₁) (.imp φ₂ ψ₂)) :=
  iffI
    (.impI (.impI (.impE (weaken1 (weaken1 (iffEL h2)))
      (.impE hyp1 (.impE (weaken1 (weaken1 (iffER h1))) hyp0)))))
    (.impI (.impI (.impE (weaken1 (weaken1 (iffER h2)))
      (.impE hyp1 (.impE (weaken1 (weaken1 (iffEL h1))) hyp0)))))

theorem notCongr {Γ : List FOFormula} {φ ψ : FOFormula}
    (h : ND Ax Γ (.iff φ ψ)) : ND Ax Γ (.iff (.not φ) (.not ψ)) :=
  impCongr h (iffRefl .bot)

/-! ### Equality Derived Rules -/

theorem eqSymm {Γ : List FOFormula} {x y : Nat} (h : ND Ax Γ (.eq x y)) : ND Ax Γ (.eq y x) :=
  .impE (.impE (.eqTrans x y x) h) (.eqRefl x)

theorem eqTrans' {Γ : List FOFormula} {x y z : Nat}
    (h1 : ND Ax Γ (.eq x y)) (h2 : ND Ax Γ (.eq y z)) : ND Ax Γ (.eq x z) :=
  .impE (.impE (.eqTrans y x z) (eqSymm h1)) h2

theorem eqMemLE {Γ : List FOFormula} {x y z : Nat}
    (heq : ND Ax Γ (.eq x y)) (hm : ND Ax Γ (.mem x z)) : ND Ax Γ (.mem y z) :=
  .impE (.impE (.eqMemL x y z) heq) hm

theorem eqMemRE {Γ : List FOFormula} {x y z : Nat}
    (heq : ND Ax Γ (.eq x y)) (hm : ND Ax Γ (.mem z x)) : ND Ax Γ (.mem z y) :=
  .impE (.impE (.eqMemR x y z) heq) hm

/-! ### Quantifier Derived Rules (First Clean, Then Unrestricted via `freshAlpha`) -/

theorem allE_same {Γ : List FOFormula} {x : Nat} {φ : FOFormula}
    (hbx : φ.hasBound x = false) (d : ND Ax Γ (.all x φ)) : ND Ax Γ φ := by
  have h := ND.allE (y := x) hbx hbx d
  rwa [FOFormula.subst_self] at h

theorem allCongr_nil {x : Nat} {φ ψ : FOFormula}
    (h : ND Ax [] (.iff φ ψ)) : ND Ax [] (.iff (.all x φ) (.all x ψ)) :=
  iffI
    (.impE .allDist (.allI (fun _ hm => nomatch hm) (iffEL h)))
    (.impE .allDist (.allI (fun _ hm => nomatch hm) (iffER h)))

theorem alphaRename_nil {x y : Nat} {φ : FOFormula}
    (hbx : φ.hasBound x = false) (hy : φ.usesVar y = false) :
    ND Ax [] (.iff (.all x φ) (.all y (φ.subst x y))) := by
  if hxy : x = y then
    subst hxy; rw [FOFormula.subst_self]; exact iffRefl _
  else
    have hby : φ.hasBound y = false := FOFormula.hasBound_eq_false_of_usesVar hy
    have h1 : ND Ax [] (.imp (.all x φ) (.all y (φ.subst x y))) := by
      refine .impI (.allI (fun ψ hψ => ?_) (.allE hbx hby hyp0))
      cases hψ with
      | head => simp [FOFormula.usesVar, natEq_false_of_ne (Ne.symm hxy), hy]
      | tail _ ht => cases ht
    have h2 : ND Ax [] (.imp (.all y (φ.subst x y)) (.all x φ)) := by
      refine .impI (.allI (fun ψ hψ => ?_) ?_)
      · cases hψ with
        | head =>
          simp [FOFormula.usesVar, natEq_false_of_ne hxy, FOFormula.usesVar_subst_self hxy φ hbx]
        | tail _ ht => cases ht
      · have he : ND Ax [.all y (φ.subst x y)] ((φ.subst x y).subst y x) :=
          ND.allE (x := y) (y := x) (φ := φ.subst x y)
            (by rw [FOFormula.hasBound_subst]; exact hby)
            (by rw [FOFormula.hasBound_subst]; exact hbx) hyp0
        rwa [FOFormula.subst_subst_cancel φ hy] at he
    exact iffI h1 h2

theorem renameBinders_iff_nil : ∀ (φ : FOFormula) (B : Nat),
    ND Ax [] (.iff φ (FOFormula.renameBinders φ B).1)
  | .bot, _ => iffRefl .bot
  | .eq x y, _ => iffRefl (.eq x y)
  | .mem x y, _ => iffRefl (.mem x y)
  | .imp φ ψ, B =>
    impCongr (renameBinders_iff_nil φ B)
      (renameBinders_iff_nil ψ (FOFormula.renameBinders φ B).2)
  | .all x φ, B => by
    simp only [FOFormula.renameBinders]
    let B' := max B (max (x + 1) φ.freshVar)
    let r := FOFormula.renameBinders φ B'
    let y := max r.2 (max (x + 1) r.1.freshVar)
    have hih : ND Ax [] (.iff φ r.1) := renameBinders_iff_nil φ B'
    have hc : ND Ax [] (.iff (.all x φ) (.all x r.1)) := allCongr_nil hih
    have hbx : r.1.hasBound x = false :=
      FOFormula.renameBinders_hasBound_false φ B' x (by omega)
    have hy : r.1.usesVar y = false :=
      FOFormula.usesVar_of_ge_freshVar r.1 (by omega)
    exact iffTrans hc (alphaRename_nil hbx hy)

theorem freshAlpha_iff {Γ : List FOFormula} (B : Nat) (φ : FOFormula) :
    ND Ax Γ (.iff φ (FOFormula.freshAlpha B φ)) :=
  weakenNil (renameBinders_iff_nil φ B)

private theorem contextEquiv {Γ₁ Γ₂ : List FOFormula} {φ : FOFormula}
    (heq : ∀ ψ, ψ ∈ Γ₁ → ND Ax Γ₂ ψ) (d : ND Ax Γ₁ φ) : ND Ax Γ₂ φ := by
  induction Γ₁ generalizing φ with
  | nil => exact weakenNil d
  | cons a L ih =>
    exact .impE (ih (fun ψ hψ => heq ψ (List.Mem.tail _ hψ)) (.impI d)) (heq a (List.Mem.head _))

/-- Unrestricted universal introduction: requires only `hasFree x = false` in `Γ`! -/
theorem allI_free {Γ : List FOFormula} {x : Nat} {φ : FOFormula}
    (hfree : ∀ ψ ∈ Γ, ψ.hasFree x = false) (d : ND Ax Γ φ) : ND Ax Γ (.all x φ) := by
  let Γ' := Γ.map (FOFormula.freshAlpha (x + 1))
  have h1 : ND Ax Γ' φ := contextEquiv (fun ψ hψ =>
    .impE (iffER (freshAlpha_iff (x + 1) ψ)) (.hyp (List.mem_map.mpr ⟨ψ, hψ, rfl⟩))) d
  have hfr' : ∀ χ ∈ Γ', χ.usesVar x = false := by
    intro χ hχ
    rcases List.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
    exact FOFormula.freshAlpha_usesVar_false (x + 1) x ψ (Nat.lt_succ_self x) (hfree ψ hψ)
  have h2 : ND Ax Γ' (.all x φ) := .allI hfr' h1
  exact contextEquiv (fun χ hχ => by
    rcases List.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
    exact .impE (iffEL (freshAlpha_iff (x + 1) ψ)) (.hyp hψ)) h2

/-- Unrestricted universal instantiation at the same variable `∀ x, φ → φ` (no `hasBound` needed!).
-/
theorem allE_same_any {Γ : List FOFormula} {x : Nat} {φ : FOFormula}
    (d : ND Ax Γ (.all x φ)) : ND Ax Γ φ := by
  let φ' := FOFormula.freshAlpha (x + 1) φ
  have hiff : ND Ax Γ (.iff φ φ') := freshAlpha_iff (x + 1) φ
  have h1 : ND Ax Γ (.all x φ') :=
    .impE (weakenNil (iffEL (allCongr_nil (renameBinders_iff_nil φ (x + 1))))) d
  have h2 : ND Ax Γ φ' :=
    allE_same (FOFormula.freshAlpha_hasBound_false (x + 1) x φ (Nat.lt_succ_self x)) h1
  exact .impE (iffER hiff) h2

/-- Vacuous quantification `φ → ∀ x, φ` whenever `x` is not free in `φ`. -/
theorem vacQuant_free {Γ : List FOFormula} {x : Nat} {φ : FOFormula}
    (hf : φ.hasFree x = false) : ND Ax Γ (.imp φ (.all x φ)) :=
  weakenNil (.impI (allI_free (fun ψ hψ => by
    cases hψ with
    | head => exact hf
    | tail _ ht => cases ht) hyp0))

/-! ### Existential Introduction & Elimination -/

theorem exI {Γ : List FOFormula} {x y : Nat} {φ : FOFormula}
    (hbx : φ.hasBound x = false) (hby : φ.hasBound y = false)
    (d : ND Ax Γ (φ.subst x y)) : ND Ax Γ (.ex x φ) :=
  notI (notE (.allE (φ := .not φ) (by simp [FOFormula.hasBound, hbx])
    (by simp [FOFormula.hasBound, hby]) hyp0) (weaken1 d))

theorem exE_free {Γ : List FOFormula} {x : Nat} {φ θ : FOFormula}
    (hΓ : ∀ ψ ∈ Γ, ψ.hasFree x = false) (hθ : θ.hasFree x = false)
    (dex : ND Ax Γ (.ex x φ)) (dbody : ND Ax (φ :: Γ) θ) : ND Ax Γ θ := by
  refine byContra (notE (weaken1 dex) (allI_free (fun ψ hψ => ?_) (notI ?_)))
  · cases hψ with
    | head => simp [FOFormula.hasFree, hθ]
    | tail _ ht => exact hΓ ψ ht
  · exact notE hyp1 (.weaken (fun _ h => by
      cases h with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (List.Mem.tail _ ht)) dbody)

/-! ### Tarski `S₂` Derived Axioms (All Constructive, Unrestricted) -/


theorem hyp3 {Γ : List FOFormula} {a b c φ : FOFormula} : ND Ax (a :: b :: c :: φ :: Γ) φ :=
  .hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))

theorem mapAx {Ax₁ Ax₂ : FOFormula → Prop} {Γ : List FOFormula} {φ : FOFormula}
    (h : ∀ ψ, Ax₁ ψ → ND Ax₂ [] ψ) (d : ND Ax₁ Γ φ) : ND Ax₂ Γ φ := by
  induction d with
  | ax ha => exact weakenNil (h _ ha)
  | hyp hm => exact .hyp hm
  | weaken hsub _ ih => exact .weaken hsub ih
  | impI _ ih => exact .impI ih
  | impE _ _ ih1 ih2 => exact .impE ih1 ih2
  | efq => exact .efq
  | dne => exact .dne
  | allI hfr _ ih => exact .allI hfr ih
  | allE hbx hby _ ih => exact .allE hbx hby ih
  | allDist => exact .allDist
  | eqRefl x => exact .eqRefl x
  | eqTrans x y z => exact .eqTrans x y z
  | eqMemL x y z => exact .eqMemL x y z
  | eqMemR x y z => exact .eqMemR x y z

theorem topI {Γ : List FOFormula} : ND Ax Γ .top :=
  id .bot

theorem mt {Γ : List FOFormula} {φ ψ : FOFormula}
    (h : ND Ax Γ (.imp φ ψ)) (hn : ND Ax Γ (.not ψ)) : ND Ax Γ (.not φ) :=
  notI (notE (weaken1 hn) (.impE (weaken1 h) hyp0))

theorem em {Γ : List FOFormula} (φ : FOFormula) : ND Ax Γ (.or φ (.not φ)) :=
  .impI hyp0

theorem byCases {Γ : List FOFormula} {φ ψ : FOFormula}
    (d1 : ND Ax (φ :: Γ) ψ) (d2 : ND Ax ((.not φ) :: Γ) ψ) : ND Ax Γ ψ :=
  orE (em φ) d1 d2

theorem iffSymm {Γ : List FOFormula} {φ ψ : FOFormula} (d : ND Ax Γ (.iff φ ψ)) :
    ND Ax Γ (.iff ψ φ) :=
  iffI (iffER d) (iffEL d)

theorem allCongr {Γ : List FOFormula} {x : Nat} {φ ψ : FOFormula}
    (h : ND Ax Γ (.all x (.iff φ ψ))) : ND Ax Γ (.iff (.all x φ) (.all x ψ)) := by
  have h1 : ND Ax Γ (.all x (.imp φ ψ)) :=
    .impE (.impE .allDist (weakenNil (.allI (fun _ hm => nomatch hm) (.impI (iffEL hyp0))))) h
  have h2 : ND Ax Γ (.all x (.imp ψ φ)) :=
    .impE (.impE .allDist (weakenNil (.allI (fun _ hm => nomatch hm) (.impI (iffER hyp0))))) h
  exact iffI (.impE .allDist h1) (.impE .allDist h2)

theorem allSwap {Γ : List FOFormula} (x y : Nat) (φ : FOFormula) :
    ND Ax Γ (.imp (.all x (.all y φ)) (.all y (.all x φ))) := by
  refine weakenNil (.impI (allI_free (fun ψ hψ => ?_) (allI_free (fun ψ hψ => ?_) ?_)))
  · cases hψ with
    | head => simp [FOFormula.hasFree]
    | tail _ ht => cases ht
  · cases hψ with
    | head => simp [FOFormula.hasFree]
    | tail _ ht => cases ht
  · exact allE_same_any (allE_same_any hyp0)

theorem b6c {Γ : List FOFormula} (x : Nat) (φ : FOFormula) :
    ND Ax Γ (.imp (.ex x (.all x φ)) φ) := by
  refine weakenNil (.impI (allE_same_any (x := x) (byContra (notE hyp1 ?_))))
  refine allI_free (fun ψ hψ => ?_) hyp0
  cases hψ with
  | head => simp [FOFormula.hasFree]
  | tail _ ht =>
    cases ht with
    | head => simp [FOFormula.hasFree]
    | tail _ ht2 => cases ht2

theorem eqSubstIff {Γ : List FOFormula} {x y : Nat} :
    ∀ (φ : FOFormula), φ.hasBound x = false → φ.hasBound y = false →
      ND Ax Γ (.imp (.eq x y) (.iff φ (φ.subst x y)))
  | .bot, _, _ => .impI (iffRefl .bot)
  | .eq a b, _, _ => by
    simp only [FOFormula.subst]
    if ha : a = x then
      subst ha
      if hb : b = a then
        subst hb
        rw [ite_eq_left rfl]
        exact .impI (iffI (.impI (.eqRefl y)) (.impI (.eqRefl b)))
      else
        rw [ite_eq_left rfl, ite_eq_right hb]
        exact .impI (iffI (.impI (eqTrans' (eqSymm hyp1) hyp0)) (.impI (eqTrans' hyp1 hyp0)))
    else if hb : b = x then
      subst hb
      rw [ite_eq_right ha, ite_eq_left rfl]
      exact .impI (iffI (.impI (eqTrans' hyp0 hyp1)) (.impI (eqTrans' hyp0 (eqSymm hyp1))))
    else
      rw [ite_eq_right ha, ite_eq_right hb]
      exact .impI (iffRefl (.eq a b))
  | .mem a b, _, _ => by
    simp only [FOFormula.subst]
    if ha : a = x then
      subst ha
      if hb : b = a then
        subst hb
        rw [ite_eq_left rfl]
        exact .impI (iffI (.impI (eqMemRE hyp1 (eqMemLE hyp1 hyp0)))
          (.impI (eqMemRE (eqSymm hyp1) (eqMemLE (eqSymm hyp1) hyp0))))
      else
        rw [ite_eq_left rfl, ite_eq_right hb]
        exact .impI (iffI (.impI (eqMemLE hyp1 hyp0)) (.impI (eqMemLE (eqSymm hyp1) hyp0)))
    else if hb : b = x then
      subst hb
      rw [ite_eq_right ha, ite_eq_left rfl]
      exact .impI (iffI (.impI (eqMemRE hyp1 hyp0)) (.impI (eqMemRE (eqSymm hyp1) hyp0)))
    else
      rw [ite_eq_right ha, ite_eq_right hb]
      exact .impI (iffRefl (.mem a b))
  | .imp φ ψ, hbx, hby => by
    simp only [FOFormula.hasBound, Bool.or_eq_false_iff] at hbx hby
    exact .impI (impCongr (.impE (weaken1 (eqSubstIff φ hbx.1 hby.1)) hyp0)
      (.impE (weaken1 (eqSubstIff ψ hbx.2 hby.2)) hyp0))
  | .all z φ, hbx, hby => by
    simp only [FOFormula.hasBound, Bool.or_eq_false_iff, natEq_eq_false] at hbx hby
    simp only [FOFormula.subst, ite_eq_right (Ne.symm hbx.1)]
    refine weakenNil (.impI (allCongr (allI_free (fun ψ hψ => ?_) ?_)))
    · cases hψ with
      | head =>
        simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hbx.1),
          natEq_false_of_ne (Ne.symm hby.1)]
      | tail _ ht => cases ht
    · exact .impE (eqSubstIff φ hbx.2 hby.2) hyp0

theorem eqSubst {Γ : List FOFormula} {x y : Nat} {φ : FOFormula}
    (hbx : φ.hasBound x = false) (hby : φ.hasBound y = false)
    (heq : ND Ax Γ (.eq x y)) (hφ : ND Ax Γ φ) : ND Ax Γ (φ.subst x y) :=
  .impE (iffEL (.impE (eqSubstIff φ hbx hby) heq)) hφ

theorem eqSubstRev {Γ : List FOFormula} {x y : Nat} {φ : FOFormula}
    (hbx : φ.hasBound x = false) (hby : φ.hasBound y = false)
    (heq : ND Ax Γ (.eq x y)) (hφ : ND Ax Γ (φ.subst x y)) : ND Ax Γ φ :=
  .impE (iffER (.impE (eqSubstIff φ hbx hby) heq)) hφ

theorem exI_same {Γ : List FOFormula} {x : Nat} {φ : FOFormula}
    (d : ND Ax Γ φ) : ND Ax Γ (.ex x φ) :=
  notI (notE (allE_same_any hyp0) (weaken1 d))

theorem exE_fresh {Γ : List FOFormula} {x : Nat} {φ θ : FOFormula}
    (hbx : φ.hasBound x = false) (dex : ND Ax Γ (.ex x φ))
    (dbody : ∀ z : Nat,
      (∀ ψ ∈ Γ, ψ.usesVar z = false) → θ.usesVar z = false →
      φ.usesVar z = false → ND Ax ((φ.subst x z) :: Γ) θ) : ND Ax Γ θ := by
  let z := max (max (x + 1) (max φ.freshVar θ.freshVar)) (FOFormula.freshVarList Γ)
  have hzΓ : ∀ ψ ∈ Γ, ψ.usesVar z = false :=
    FOFormula.usesVar_mem_of_ge_freshVarList (Nat.le_max_right _ _)
  have hzθ : θ.usesVar z = false := FOFormula.usesVar_of_ge_freshVar θ (by omega)
  have hzφ : φ.usesVar z = false := FOFormula.usesVar_of_ge_freshVar φ (by omega)
  have hexz : ND Ax Γ (.ex z (φ.subst x z)) :=
    .impE (weakenNil (iffEL (notCongr (alphaRename_nil (φ := .not φ)
      (by simp [FOFormula.hasBound, hbx]) (by simp [FOFormula.usesVar, hzφ]))))) dex
  exact exE_free (fun ψ hψ => FOFormula.hasFree_eq_false_of_usesVar (hzΓ ψ hψ))
    (FOFormula.hasFree_eq_false_of_usesVar hzθ) hexz (dbody z hzΓ hzθ hzφ)

theorem exCongr {Γ : List FOFormula} {x : Nat} {φ ψ : FOFormula}
    (h : ND Ax Γ (.all x (.iff φ ψ))) : ND Ax Γ (.iff (.ex x φ) (.ex x ψ)) :=
  notCongr (allCongr (.impE (.impE .allDist
    (weakenNil (.allI (fun _ hm => nomatch hm) (.impI (notCongr hyp0))))) h))

theorem b1 {Γ : List FOFormula} (φ ψ χ : FOFormula) :
    ND Ax Γ (.imp (.imp φ ψ) (.imp (.imp ψ χ) (.imp φ χ))) :=
  .impI (.impI (impTrans hyp1 hyp0))

theorem b2 {Γ : List FOFormula} (φ : FOFormula) :
    ND Ax Γ (.imp (.imp (.not φ) φ) φ) :=
  .impI (byContra (notE hyp0 (.impE hyp1 hyp0)))

theorem b3 {Γ : List FOFormula} (φ ψ : FOFormula) :
    ND Ax Γ (.imp φ (.imp (.not φ) ψ)) :=
  .impI (.impI (absurd hyp1 hyp0))

theorem b7 {Γ : List FOFormula} (x y : Nat) : ND Ax Γ (.ex x (.eq x y)) := by
  have heq : ((FOFormula.eq x y).subst x y) = .eq y y := by
    simp [FOFormula.subst]
  exact exI (x := x) (y := y) (φ := .eq x y) rfl rfl (heq ▸ .eqRefl y)

end ND

end OpenTuring.ClassicalProof.Named
