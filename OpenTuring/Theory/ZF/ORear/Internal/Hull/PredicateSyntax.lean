/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Theory.ZF.ORear.Internal.Hull.PredicateDeduction

/-! Set operations and schematic Separation and Replacement for predicate formulas. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal.Hull

open OpenTuring.Calculus.ORear
open OpenTuring.ClassicalProof.Named
open OpenTuring.Theory.ZF.ORear

def fSubP (B a b : Nat) : FOFormulaP := .all B (.imp (.mem B a) (.mem B b))

def fRegOnP (B h : Nat) : FOFormulaP :=
  .all B (.imp (.and (fSubP (B + 1) B h) (.ex (B + 1) (.mem (B + 1) B)))
    (.ex (B + 1) (.and (.mem (B + 1) B)
      (.all (B + 2) (.imp (.mem (B + 2) B) (.not (.mem (B + 2) (B + 1))))))))

def fIsHierP (B h : Nat) : FOFormulaP :=
  .and (fRegOnP B h)
    (.all B (.imp (.mem B h) (.all (B + 1) (.iff (.mem (B + 1) B)
      (.ex (B + 2) (.and (.mem (B + 2) h)
        (.and (.mem (B + 2) B) (fSubP (B + 3) (B + 1) (B + 2)))))))))

def fWFP (K x : Nat) : FOFormulaP :=
  .ex K (.and (fIsHierP (K + 1) K) (.ex (K + 1) (.and (.mem (K + 1) K) (.mem x (K + 1)))))

def fStgP (K s : Nat) : FOFormulaP :=
  .ex K (.and (fIsHierP (K + 1) K) (.mem s K))

@[simp] theorem toFormulaP_fIsHier (B h : Nat) : toFormulaP (fIsHier B h) = fIsHierP B h := rfl
@[simp] theorem toFormulaP_fWF (K x : Nat) : toFormulaP (fWF K x) = fWFP K x := rfl
@[simp] theorem toFormulaP_fStg (K s : Nat) : toFormulaP (ZFStages.fStg K s) = fStgP K s := rfl

def extShapeP (a b z : Nat) : FOFormulaP := .imp (.all z (.iff (.mem z a) (.mem z b))) (.eq a b)

def repShapeP (a b x y z : Nat) (R : FOFormulaP) : FOFormulaP :=
  .imp (.all x (.ex y (.all z (.imp R (.eq z y)))))
    (.ex b (.all z (.iff (.mem z b) (.ex x (.and (.mem x a) R)))))

def powShapeP (a p z t : Nat) : FOFormulaP :=
  .ex p (.all z (.iff (.mem z p) (.all t (.imp (.mem t z) (.mem t a)))))

def unionShapeP (a u z y : Nat) : FOFormulaP :=
  .ex u (.all z (.iff (.mem z u) (.ex y (.and (.mem z y) (.mem y a)))))

def emptyShapeP (e z : Nat) : FOFormulaP := .ex e (.all z (.not (.mem z e)))

def pairShapeP (s x y z : Nat) : FOFormulaP :=
  .ex s (.all z (.iff (.mem z s) (.or (.eq z x) (.eq z y))))

def infShapeP (x y a z b : Nat) : FOFormulaP :=
  .ex y (.and (.mem x y) (.all a (.imp (.mem a y)
    (.ex z (.and (.mem z y) (.all b (.iff (.mem b z) (.eq b a))))))))

def ExtStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (a b z : Nat), z ≠ a → z ≠ b → NDP ZFAxP Γ (extShapeP a b z)

def SepStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (a b z : Nat) (φ : FOFormulaP),
    a ≠ b → a ≠ z → b ≠ z → φ.usesVar b = false → φ.hasBound z = false →
    NDP ZFAxP Γ (.ex b (.all z (.iff (.mem z b) (.and (.mem z a) φ))))

def RepStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (a b x y z : Nat) (R : FOFormulaP),
    a ≠ b → a ≠ x → a ≠ y → a ≠ z → b ≠ x → b ≠ y → b ≠ z → x ≠ y → x ≠ z → y ≠ z →
    R.usesVar b = false → R.usesVar y = false → R.hasBound x = false → R.hasBound z = false →
    NDP ZFAxP Γ (repShapeP a b x y z R)

def PowStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (a p z t : Nat),
    a ≠ p → a ≠ z → a ≠ t → p ≠ z → p ≠ t → z ≠ t → NDP ZFAxP Γ (powShapeP a p z t)

def UnionStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (a u z y : Nat),
    a ≠ u → a ≠ z → a ≠ y → u ≠ z → u ≠ y → z ≠ y → NDP ZFAxP Γ (unionShapeP a u z y)

def EmptyStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (e z : Nat), e ≠ z → NDP ZFAxP Γ (emptyShapeP e z)

def PairStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (s x y z : Nat),
    s ≠ x → s ≠ y → s ≠ z → z ≠ x → z ≠ y → NDP ZFAxP Γ (pairShapeP s x y z)

def InfStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (x y a z b : Nat),
    x ≠ y → x ≠ a → x ≠ z → x ≠ b → y ≠ a → y ≠ z → y ≠ b → a ≠ z → a ≠ b → z ≠ b →
    NDP ZFAxP Γ (infShapeP x y a z b)

structure BasicSetsKitP : Type where
  ext : ExtStmtP
  sep : SepStmtP
  rep : RepStmtP
  pow : PowStmtP
  union : UnionStmtP
  empty : EmptyStmtP
  pair : PairStmtP
  inf : InfStmtP

def WFShiftStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (K K' x : Nat), x < K → x < K' →
    NDP ZFAxP Γ (.iff (fWFP K x) (fWFP K' x))

def WFNonemptyStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (K x : Nat), x < K → NDP ZFAxP Γ (.ex x (fWFP K x))

def WFNotSelfStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (K x : Nat), x < K → NDP ZFAxP Γ (.imp (fWFP K x) (.not (.mem x x)))

def WFElemStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (K x y : Nat), x < K → y < K → x ≠ y →
    NDP ZFAxP Γ (.imp (fWFP K x) (.imp (.mem y x) (fWFP K y)))

def WFSetStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (K c u : Nat), c < K → u < K → c ≠ u →
    NDP ZFAxP Γ (.imp (.all u (.imp (.mem u c) (fWFP K u))) (fWFP K c))

def CollWFStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (K X W p w : Nat) (ψ : FOFormulaP),
    X < K → W < K → p < K → w < K → ψ.freshVar ≤ K →
    X ≠ W → X ≠ p → X ≠ w → W ≠ p → W ≠ w → p ≠ w →
    ψ.usesVar W = false → ψ.usesVar X = false → ψ.hasBound p = false → ψ.hasBound w = false →
    NDP ZFAxP Γ (.ex W (.and (fWFP K W)
      (.all p (.imp (.mem p X)
        (.imp (.ex w (.and (fWFP K w) ψ)) (.ex w (.and (.mem w W) ψ)))))))

def MinWitStmtP : Type :=
  ∀ (Γ : List FOFormulaP) (K w v H S : Nat) (ψ : FOFormulaP),
    w < K → v < K → H < K → S < K → ψ.freshVar ≤ K →
    w ≠ v → w ≠ H → w ≠ S → v ≠ H → v ≠ S → H ≠ S →
    ψ.usesVar v = false → ψ.usesVar H = false → ψ.usesVar S = false → ψ.hasBound w = false →
    NDP ZFAxP Γ (.imp (.ex w (.and (fWFP K w) ψ))
      (.ex w (.and (fWFP K w) (.and ψ
        (.all H (.imp (fIsHierP K H) (.all S (.imp (.mem S H)
          (.imp (.ex v (.and (.mem v S) (ψ.subst w v))) (.mem w S))))))))))

structure StagesKitP : Type where
  shift : WFShiftStmtP
  nonempty : WFNonemptyStmtP
  notSelf : WFNotSelfStmtP
  elem : WFElemStmtP
  set : WFSetStmtP
  coll : CollWFStmtP
  minWit : MinWitStmtP

def psi2P (ψ : FOFormulaP) (d h u p : Nat) : FOFormulaP := (ψ.subst d u).subst h p

def hullClosP (K : Nat) (ψ : FOFormulaP) (d h C u p w : Nat) : FOFormulaP :=
  .all u (.imp (fWFP K u) (.imp (.mem u C)
    (.and (.ex p (.and (fWFP K p) (psi2P ψ d h u p)))
      (.all p (.imp (fWFP K p) (.imp (fSubP K p u)
        (.imp (.ex w (.and (fWFP K w) (psi2P ψ d h w p)))
          (.ex w (.and (fWFP K w) (.and (.mem w C) (psi2P ψ d h w p)))))))))))

def hullSeedP (K : Nat) (ψ : FOFormulaP) (d C w : Nat) : FOFormulaP :=
  .imp (.ex w (.and (fWFP K w) (ψ.subst d w)))
    (.ex w (.and (fWFP K w) (.and (.mem w C) (ψ.subst d w))))


section RepSep
variable {Ax : FOFormulaP → Prop}

def ndInst {Γ : List FOFormulaP} {x y : Nat} {φ : FOFormulaP}
    (hbx : φ.hasBound x = false) (hby : φ.hasBound y = false) (h : NDP Ax [] φ) :
    NDP Ax Γ (φ.subst x y) :=
  NDP.weakenNil (.allE hbx hby (NDP.allI rfl h))

def ndIffMP {Γ : List FOFormulaP} {φ ψ : FOFormulaP}
    (h : NDP Ax Γ (.iff φ ψ)) (d : NDP Ax Γ φ) : NDP Ax Γ ψ :=
  .impE (NDP.iffEL h) d

def ndIffMPR {Γ : List FOFormulaP} {φ ψ : FOFormulaP}
    (h : NDP Ax Γ (.iff φ ψ)) (d : NDP Ax Γ ψ) : NDP Ax Γ φ :=
  .impE (NDP.iffER h) d

def exCongrNil {x : Nat} {φ ψ : FOFormulaP} (h : NDP Ax [] (.iff φ ψ)) :
    NDP Ax [] (.iff (.ex x φ) (.ex x ψ)) :=
  NDP.notCongr (NDP.allCongr_nil (NDP.notCongr h))

def andCongrG {Γ : List FOFormulaP} {φ₁ φ₂ ψ₁ ψ₂ : FOFormulaP}
    (h1 : NDP Ax Γ (.iff φ₁ φ₂)) (h2 : NDP Ax Γ (.iff ψ₁ ψ₂)) :
    NDP Ax Γ (.iff (.and φ₁ ψ₁) (.and φ₂ ψ₂)) :=
  NDP.notCongr (NDP.impCongr h1 (NDP.notCongr h2))

def iffCongrG {Γ : List FOFormulaP} {φ₁ φ₂ ψ₁ ψ₂ : FOFormulaP}
    (h1 : NDP Ax Γ (.iff φ₁ φ₂)) (h2 : NDP Ax Γ (.iff ψ₁ ψ₂)) :
    NDP Ax Γ (.iff (.iff φ₁ ψ₁) (.iff φ₂ ψ₂)) :=
  andCongrG (NDP.impCongr h1 h2) (NDP.impCongr h2 h1)

def orCongrG {Γ : List FOFormulaP} {φ₁ φ₂ ψ₁ ψ₂ : FOFormulaP}
    (h1 : NDP Ax Γ (.iff φ₁ φ₂)) (h2 : NDP Ax Γ (.iff ψ₁ ψ₂)) :
    NDP Ax Γ (.iff (.or φ₁ ψ₁) (.or φ₂ ψ₂)) :=
  NDP.impCongr (NDP.notCongr h1) h2

def exAlphaNil {x y : Nat} {φ : FOFormulaP}
    (hbx : φ.hasBound x = false) (hy : φ.usesVar y = false) :
    NDP Ax [] (.iff (.ex x φ) (.ex y (φ.subst x y))) := by
  have hbx' : (FOFormulaP.not φ).hasBound x = false := by
    simp only [FOFormulaP.not, FOFormulaP.hasBound, hbx, Bool.or_false]
  have hy' : (FOFormulaP.not φ).usesVar y = false := by
    simp only [FOFormulaP.not, FOFormulaP.usesVar, hy, Bool.or_false]
  exact NDP.notCongr (NDP.alphaRename_nil (Ax := Ax) hbx' hy')

def allVacIff {Γ : List FOFormulaP} {x : Nat} {φ : FOFormulaP} (hf : φ.hasFree x = false) :
    NDP Ax Γ (.iff (.all x φ) φ) :=
  NDP.iffI (.impI (NDP.allE_same_any NDP.hyp0)) (NDP.vacQuant_free hf)

def allMonoNil {x : Nat} {φ ψ : FOFormulaP} (h : NDP Ax [] (.imp φ ψ)) :
    NDP Ax [] (.imp (.all x φ) (.all x ψ)) :=
  NDP.allDist (NDP.allI rfl h)

def exMonoNil {x : Nat} {φ ψ : FOFormulaP} (h : NDP Ax [] (.imp φ ψ)) :
    NDP Ax [] (.imp (.ex x φ) (.ex x ψ)) :=
  NDP.impI (NDP.notI (NDP.notE (NDP.weaken1 NDP.hyp0)
    (.impE (NDP.weakenNil (allMonoNil (x := x) (NDP.impI (NDP.notI
      (NDP.notE (NDP.weaken1 NDP.hyp0) (.impE (NDP.weakenNil h) NDP.hyp0)))))) NDP.hyp0)))




theorem subst_comm {x y u v : Nat} (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) :
    ∀ φ : FOFormulaP, (φ.subst x y).subst u v = (φ.subst u v).subst x y
  | .bot => rfl
  | .eq a b => by
    simp only [FOFormulaP.subst]
    have key : ∀ c : Nat, (if (if c = x then y else c) = u then v else (if c = x then y else c)) =
        (if (if c = u then v else c) = x then y else (if c = u then v else c)) := by
      intro c
      by_cases hcx : c = x
      · rw [hcx]; simp [hyu, hxu]
      · by_cases hcu : c = u
        · have hux : u ≠ x := fun h => hcx (hcu.trans h)
          rw [hcu]; simp [hux, Ne.symm hxv]
        · simp [hcx, hcu]
    rw [key a, key b]
  | .mem a b => by
    simp only [FOFormulaP.subst]
    have key : ∀ c : Nat, (if (if c = x then y else c) = u then v else (if c = x then y else c)) =
        (if (if c = u then v else c) = x then y else (if c = u then v else c)) := by
      intro c
      by_cases hcx : c = x
      · rw [hcx]; simp [hyu, hxu]
      · by_cases hcu : c = u
        · have hux : u ≠ x := fun h => hcx (hcu.trans h)
          rw [hcu]; simp [hux, Ne.symm hxv]
        · simp [hcx, hcu]
    rw [key a, key b]
  | .pred p xs hok => by
    simp only [FOFormulaP.subst]
    congr 1
    clear hok
    induction xs with
    | nil => rfl
    | cons a as ih =>
      simp only [FOFormulaP.listSubst_cons]
      have ha : (if (if a = x then y else a) = u then v else (if a = x then y else a)) =
          (if (if a = u then v else a) = x then y else (if a = u then v else a)) := by
        by_cases hax : a = x
        · rw [hax]; simp [hyu, hxu]
        · by_cases hau : a = u
          · have hux : u ≠ x := fun h => hax (hau.trans h)
            rw [hau]; simp [hux, Ne.symm hxv]
          · simp [hax, hau]
      rw [ha, ih]
  | .imp φ ψ => by
    simp only [FOFormulaP.subst]
    rw [subst_comm hxu hxv hyu φ, subst_comm hxu hxv hyu ψ]
  | .all w φ => by
    by_cases hwx : w = x
    · rw [hwx]; simp [FOFormulaP.subst, hxu]
    · by_cases hwu : w = u
      · rw [hwu]
        have hux : u ≠ x := fun h => hwx (hwu.trans h)
        simp [FOFormulaP.subst, hux]
      · simp only [FOFormulaP.subst, ite_eq_right hwx, ite_eq_right hwu]
        rw [subst_comm hxu hxv hyu φ]



theorem repShapeP_subst (a b x y z u v : Nat) (R : FOFormulaP)
    (hbu : b ≠ u) (hxu : x ≠ u) (hyu : y ≠ u) (hzu : z ≠ u) :
    (repShapeP a b x y z R).subst u v =
      repShapeP (if a = u then v else a) b x y z (R.subst u v) := by
  simp [repShapeP, FOFormulaP.subst, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
    hbu, hxu, hyu, hzu]

theorem repShapeP_hasBound (a b x y z v : Nat) (R : FOFormulaP) :
    (repShapeP a b x y z R).hasBound v =
      (natEq v x || natEq v y || natEq v z || natEq v b || R.hasBound v) := by
  simp only [repShapeP, FOFormulaP.hasBound, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not,
    FOFormulaP.ex, Bool.or_false]
  cases natEq v x <;> cases natEq v y <;> cases natEq v z <;> cases natEq v b <;>
    cases R.hasBound v <;> rfl

theorem repShapeP_usesVar_false (a b x y z v : Nat) (R : FOFormulaP)
    (ha : v ≠ a) (hb : v ≠ b) (hx : v ≠ x) (hy : v ≠ y) (hz : v ≠ z) (hR : R.usesVar v = false) :
    (repShapeP a b x y z R).usesVar v = false := by
  simp [repShapeP, FOFormulaP.usesVar, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not,
    FOFormulaP.ex,
    natEq, ha, hb, hx, hy, hz, hR]

def repShapeP_congr {Ax : FOFormulaP → Prop} (a b x y z : Nat) {R R' : FOFormulaP}
    (h : NDP Ax [] (.iff R R')) :
    NDP Ax [] (.iff (repShapeP a b x y z R) (repShapeP a b x y z R')) :=
  NDP.impCongr
    (NDP.allCongr_nil (exCongrNil (NDP.allCongr_nil (NDP.impCongr h (NDP.iffRefl _)))))
    (exCongrNil (NDP.allCongr_nil (iffCongrG (NDP.iffRefl _)
      (exCongrNil (andCongrG (NDP.iffRefl _) h)))))

/-- The raw axiom formula in the `ψ`-slot used by `rep_core`. -/
def repPsi (R : FOFormulaP) (x z : Nat) : FOFormulaP := (R.subst x 3).subst z 2

def rep_core (a b x y z : Nat) (R : FOFormulaP)
    (ha : 4 ≤ a) (hb : 4 ≤ b) (hx : 4 ≤ x) (hy : 4 ≤ y) (hz : 4 ≤ z)
    (hab : a ≠ b) (hax : a ≠ x) (_hay : a ≠ y) (haz : a ≠ z) (_hbx : b ≠ x) (_hby : b ≠ y)
    (hbz : b ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hR0 : R.usesVar 0 = false) (hR1 : R.usesVar 1 = false) (hR2 : R.usesVar 2 = false)
    (hR3 : R.usesVar 3 = false) (hRb : R.usesVar b = false) (hRy : R.usesVar y = false)
    (hRbx : R.hasBound x = false) (hRbz : R.hasBound z = false) (hRba : R.hasBound a = false) :
    NDP ZFAxP [] (repShapeP a b x y z R) := by
  -- Facts about `R3 := R[x:=3]` and `ψ := R3[z:=2]`.
  have hR3_0 : (R.subst x 3).usesVar 0 = false := FOFormulaP.usesVar_subst_ne (by omega) R hR0
  have hR3_1 : (R.subst x 3).usesVar 1 = false := FOFormulaP.usesVar_subst_ne (by omega) R hR1
  have hR3_2 : (R.subst x 3).usesVar 2 = false := FOFormulaP.usesVar_subst_ne (by omega) R hR2
  have hR3_b : (R.subst x 3).usesVar b = false := FOFormulaP.usesVar_subst_ne (by omega) R hRb
  have hR3_y : (R.subst x 3).usesVar y = false := FOFormulaP.usesVar_subst_ne (by omega) R hRy
  have hR3_x : (R.subst x 3).usesVar x = false := FOFormulaP.usesVar_subst_self (by omega) R hRbx
  have hRhb3 : R.hasBound 3 = false := FOFormulaP.hasBound_eq_false_of_usesVar hR3
  have hRhb1 : R.hasBound 1 = false := FOFormulaP.hasBound_eq_false_of_usesVar hR1
  have hRhb2 : R.hasBound 2 = false := FOFormulaP.hasBound_eq_false_of_usesVar hR2
  have hRhb0 : R.hasBound 0 = false := FOFormulaP.hasBound_eq_false_of_usesVar hR0
  have hRhby : R.hasBound y = false := FOFormulaP.hasBound_eq_false_of_usesVar hRy
  have hRhbb : R.hasBound b = false := FOFormulaP.hasBound_eq_false_of_usesVar hRb
  have hR3hb : ∀ v, (R.subst x 3).hasBound v = R.hasBound v :=
    fun v => FOFormulaP.hasBound_subst v x 3 R
  have hψhb : ∀ v, (repPsi R x z).hasBound v = R.hasBound v := fun v => by
    unfold repPsi; rw [FOFormulaP.hasBound_subst, FOFormulaP.hasBound_subst]
  have hψ0 : (repPsi R x z).usesVar 0 = false :=
    FOFormulaP.usesVar_subst_ne (by omega) _ hR3_0
  have hψ1 : (repPsi R x z).usesVar 1 = false :=
    FOFormulaP.usesVar_subst_ne (by omega) _ hR3_1
  have hψb : (repPsi R x z).usesVar b = false :=
    FOFormulaP.usesVar_subst_ne (by omega) _ hR3_b
  have hψz : (repPsi R x z).usesVar z = false :=
    FOFormulaP.usesVar_subst_self (by omega) _ (by rw [hR3hb]; exact hRbz)
  have hψx : (repPsi R x z).usesVar x = false :=
    FOFormulaP.usesVar_subst_ne (by omega) _ hR3_x
  have hψf1 : (repPsi R x z).hasFree 1 = false := FOFormulaP.hasFree_eq_false_of_usesVar hψ1
  -- Raw axiom instance with `0 := a`.
  have hraw : NDP ZFAxP [] (foAxRepP (repPsi R x z)) := .ax (ZFAxP.rep _)
  have hb0 : (foAxRepP (repPsi R x z)).hasBound 0 = false := by
    simp [foAxRepP, foAxRepRhsP, FOFormulaP.hasBound, FOFormulaP.iff, FOFormulaP.and,
      FOFormulaP.not,
      FOFormulaP.ex, natEq, hψhb, hRhb0]
  have hba : (foAxRepP (repPsi R x z)).hasBound a = false := by
    have ha1 : a ≠ 1 := by omega
    have ha2 : a ≠ 2 := by omega
    have ha3 : a ≠ 3 := by omega
    simp [foAxRepP, foAxRepRhsP, FOFormulaP.hasBound, FOFormulaP.iff, FOFormulaP.and,
      FOFormulaP.not,
      FOFormulaP.ex, natEq, hψhb, hRba, ha1, ha2, ha3]
  have hrawA := ndInst (Γ := []) (x := 0) (y := a) hb0 hba hraw
  have hrawA_eq : (foAxRepP (repPsi R x z)).subst 0 a =
      .imp (.all 3 (.ex 1 (.all 2 (.imp (.all 1 (repPsi R x z)) (.eq 2 1)))))
        (.ex 1 (.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (.all 1 (repPsi R x z))))))) := by
    simp [foAxRepP, foAxRepRhsP, FOFormulaP.subst, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not,
      FOFormulaP.ex, FOFormulaP.subst_noop (y := a) _ hψ0]
  rw [hrawA_eq] at hrawA
  -- Hypothesis `H` and its instance at `x := 3`.
  have hH1 : NDP ZFAxP [FOFormulaP.all x (.ex y (.all z (.imp R (.eq z y))))]
      (.ex y (.all z (.imp (R.subst x 3) (.eq z y)))) := by
    have hbx1 : (FOFormulaP.ex y (.all z (.imp R (.eq z y)))).hasBound x = false := by
      simp [FOFormulaP.hasBound, FOFormulaP.ex, FOFormulaP.not, natEq, hxy, hxz, hRbx]
    have hbx2 : (FOFormulaP.ex y (.all z (.imp R (.eq z y)))).hasBound 3 = false := by
      have hy3 : (3 : Nat) ≠ y := by omega
      have hz3 : (3 : Nat) ≠ z := by omega
      simp [FOFormulaP.hasBound, FOFormulaP.ex, FOFormulaP.not, natEq, hy3, hz3, hRhb3]
    have h :=
      NDP.allE (Ax := ZFAxP) (Γ := [FOFormulaP.all x (.ex y (.all z (.imp R (.eq z y))))])
      hbx1 hbx2 NDP.hyp0
    have heq : (FOFormulaP.ex y (.all z (.imp R (.eq z y)))).subst x 3 =
        .ex y (.all z (.imp (R.subst x 3) (.eq z y))) := by
      simp [FOFormulaP.subst, FOFormulaP.ex, FOFormulaP.not, Ne.symm hxy, Ne.symm hxz]
    rwa [heq] at h
  have hiff1 : NDP ZFAxP [] (.iff (.ex y (.all z (.imp (R.subst x 3) (.eq z y))))
      (.ex 1 (.all 2 (.imp (.all 1 (repPsi R x z)) (.eq 2 1))))) := by
    have hba1 : (FOFormulaP.all z (.imp (R.subst x 3) (.eq z y))).hasBound y = false := by
      simp [FOFormulaP.hasBound, natEq, hyz, hR3hb, hRhby]
    have hya1 : (FOFormulaP.all z (.imp (R.subst x 3) (.eq z y))).usesVar 1 = false := by
      have h1z : (1 : Nat) ≠ z := by omega
      have h1y : (1 : Nat) ≠ y := by omega
      simp [FOFormulaP.usesVar, natEq, h1z, h1y, hR3_1]
    have ha1 := exAlphaNil (Ax := ZFAxP) hba1 hya1
    have hs1 : (FOFormulaP.all z (.imp (R.subst x 3) (.eq z y))).subst y 1 =
        .all z (.imp (R.subst x 3) (.eq z 1)) := by
      simp [FOFormulaP.subst, Ne.symm hyz, FOFormulaP.subst_noop (y := 1) _ hR3_y]
    rw [hs1] at ha1
    have hbb1 : (FOFormulaP.imp (R.subst x 3) (.eq z 1)).hasBound z = false := by
      simp [FOFormulaP.hasBound, hR3hb, hRbz]
    have hyb1 : (FOFormulaP.imp (R.subst x 3) (.eq z 1)).usesVar 2 = false := by
      have h2z : (2 : Nat) ≠ z := by omega
      simp [FOFormulaP.usesVar, natEq, h2z, hR3_2]
    have hb1 := NDP.alphaRename_nil (Ax := ZFAxP) hbb1 hyb1
    have hs2 : (FOFormulaP.imp (R.subst x 3) (.eq z 1)).subst z 2 =
        .imp (repPsi R x z) (.eq 2 1) := by
      have hz1 : z ≠ 1 := by omega
      simp [FOFormulaP.subst, repPsi, Ne.symm hz1]
    rw [hs2] at hb1
    have hc :
      NDP ZFAxP [] (.iff (.imp (repPsi R x z) (.eq 2 1)) (.imp (.all 1 (repPsi R x z))
      (.eq 2 1))) :=
      NDP.impCongr (NDP.iffSymm (allVacIff hψf1)) (NDP.iffRefl _)
    exact NDP.iffTrans ha1 (exCongrNil (NDP.iffTrans hb1 (NDP.allCongr_nil hc)))
  have hHf3 : (FOFormulaP.all x (.ex y (.all z (.imp R (.eq z y))))).hasFree 3 = false := by
    apply FOFormulaP.hasFree_eq_false_of_usesVar
    have h3x : (3 : Nat) ≠ x := by omega
    have h3y : (3 : Nat) ≠ y := by omega
    have h3z : (3 : Nat) ≠ z := by omega
    simp [FOFormulaP.usesVar, FOFormulaP.ex, FOFormulaP.not, natEq, h3x, h3y, h3z, hR3]
  have hRH : NDP ZFAxP [FOFormulaP.all x (.ex y (.all z (.imp R (.eq z y))))]
      (.all 3 (.ex 1 (.all 2 (.imp (.all 1 (repPsi R x z)) (.eq 2 1))))) :=
    NDP.allI_free (fun χ hχ => by
      cases hχ with
      | head => exact hHf3
      | tail _ ht => cases ht) (ndIffMP (NDP.weakenNil hiff1) hH1)
  have hRC :=
    NDP.impE (NDP.weakenNil (Γ := [FOFormulaP.all x (.ex y (.all z (.imp R (.eq z y))))]) hrawA) hRH
  -- Convert the raw conclusion to the target conclusion.
  have hiff2 : NDP ZFAxP [] (.iff
      (.ex 1 (.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (.all 1 (repPsi R x z)))))))
      (.ex b (.all z (.iff (.mem z b) (.ex x (.and (.mem x a) R)))))) := by
    have hd : NDP ZFAxP [] (.iff
        (.ex 1 (.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (.all 1 (repPsi R x z)))))))
        (.ex 1 (.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (repPsi R x z))))))) :=
      exCongrNil (NDP.allCongr_nil (iffCongrG (NDP.iffRefl _)
        (exCongrNil (andCongrG (NDP.iffRefl _) (allVacIff hψf1)))))
    have hbe :
      (FOFormulaP.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (repPsi R x z))))).hasBound 1
        = false := by
      simp [FOFormulaP.hasBound, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
        natEq,
        hψhb, hRhb1]
    have hye :
      (FOFormulaP.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (repPsi R x z))))).usesVar b
        = false := by
      have hb1 : b ≠ 1 := by omega
      have hb2 : b ≠ 2 := by omega
      have hb3 : b ≠ 3 := by omega
      simp [FOFormulaP.usesVar, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
        natEq,
        hb1, hb2, hb3, Ne.symm hab, hψb]
    have he := exAlphaNil (Ax := ZFAxP) hbe hye
    have hse :
      (FOFormulaP.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 3 a) (repPsi R x z))))).subst 1 b
        = .all 2 (.iff (.mem 2 b) (.ex 3 (.and (.mem 3 a) (repPsi R x z)))) := by
      have ha1 : a ≠ 1 := by omega
      simp [FOFormulaP.subst, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex, ha1,
        FOFormulaP.subst_noop (y := b) _ hψ1]
    rw [hse] at he
    have hbf : (FOFormulaP.iff (.mem 2 b) (.ex 3 (.and (.mem 3 a) (repPsi R x z)))).hasBound 2
        = false := by
      simp [FOFormulaP.hasBound, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
        natEq,
        hψhb, hRhb2]
    have hyf : (FOFormulaP.iff (.mem 2 b) (.ex 3 (.and (.mem 3 a) (repPsi R x z)))).usesVar z
        = false := by
      have hz2 : z ≠ 2 := by omega
      have hz3 : z ≠ 3 := by omega
      simp [FOFormulaP.usesVar, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
        natEq,
        hz2, hz3, Ne.symm hbz, Ne.symm haz, hψz]
    have hf := NDP.alphaRename_nil (Ax := ZFAxP) hbf hyf
    have hsf : (FOFormulaP.iff (.mem 2 b) (.ex 3 (.and (.mem 3 a) (repPsi R x z)))).subst 2 z
        = .iff (.mem z b) (.ex 3 (.and (.mem 3 a) (R.subst x 3))) := by
      have hb2 : b ≠ 2 := by omega
      have ha2 : a ≠ 2 := by omega
      have hc : (repPsi R x z).subst 2 z = R.subst x 3 := by
        unfold repPsi; exact FOFormulaP.subst_subst_cancel _ hR3_2
      simp [FOFormulaP.subst, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex, hb2,
        ha2, hc]
    rw [hsf] at hf
    have hbg : (FOFormulaP.and (.mem 3 a) (R.subst x 3)).hasBound 3 = false := by
      simp [FOFormulaP.hasBound, FOFormulaP.and, FOFormulaP.not, hR3hb, hRhb3]
    have hyg : (FOFormulaP.and (.mem 3 a) (R.subst x 3)).usesVar x = false := by
      have hx3 : x ≠ 3 := by omega
      simp [FOFormulaP.usesVar, FOFormulaP.and, FOFormulaP.not, natEq, hx3, Ne.symm hax, hR3_x]
    have hg := exAlphaNil (Ax := ZFAxP) hbg hyg
    have hsg : (FOFormulaP.and (.mem 3 a) (R.subst x 3)).subst 3 x = .and (.mem x a) R := by
      have ha3 : a ≠ 3 := by omega
      simp [FOFormulaP.subst, FOFormulaP.and, FOFormulaP.not, ha3,
        FOFormulaP.subst_subst_cancel R hR3]
    rw [hsg] at hg
    exact NDP.iffTrans hd (NDP.iffTrans he
      (exCongrNil (NDP.iffTrans hf (NDP.allCongr_nil (iffCongrG (NDP.iffRefl _) hg)))))
  exact NDP.impI (ndIffMP (NDP.weakenNil hiff2) hRC)

/-- General-position Replacement (`RepStmtP`). -/
def repStmt : RepStmtP := by
  intro Γ a b x y z R hab hax hay haz hbx hby hbz hxy hxz hyz hRb hRy hRbx hRbz
  let M := a + b + x + y + z + R.freshVar
  have hM : M = a + b + x + y + z + R.freshVar := rfl
  have hRu : ∀ v, M < v → R.usesVar v = false := fun v hv =>
    FOFormulaP.usesVar_of_ge_freshVar R (by omega)
  have hRf : ∀ v, M < v → R.hasFree v = false := fun v hv =>
    FOFormulaP.hasFree_eq_false_of_usesVar (hRu v hv)
  -- W1: freshen the binders of `R` above `M + 20`.
  have hR1iff : NDP ZFAxP [] (.iff R (FOFormulaP.freshAlpha (M + 20) R)) :=
    NDP.freshAlpha_iff (M + 20) R
  have hR1hb : ∀ v, v < M + 20 → (FOFormulaP.freshAlpha (M + 20) R).hasBound v = false :=
    fun v hv => FOFormulaP.freshAlpha_hasBound_false (M + 20) v R hv
  have hR1u : ∀ v, v < M + 20 → R.hasFree v = false →
      (FOFormulaP.freshAlpha (M + 20) R).usesVar v = false :=
    fun v hv hf => FOFormulaP.freshAlpha_usesVar_false (M + 20) v R hv hf
  generalize FOFormulaP.freshAlpha (M + 20) R = R1 at hR1iff hR1hb hR1u
  have hR1_b : R1.usesVar b = false :=
    hR1u b (by omega) (FOFormulaP.hasFree_eq_false_of_usesVar hRb)
  have hR1_y : R1.usesVar y = false :=
    hR1u y (by omega) (FOFormulaP.hasFree_eq_false_of_usesVar hRy)
  have hR1_big : ∀ v, M < v → v < M + 20 → R1.usesVar v = false :=
    fun v h1 h2 => hR1u v h2 (hRf v h1)
  have hW1 := repShapeP_congr (Ax := ZFAxP) a b x y z hR1iff
  -- W2: rename the binders `x, y, z, b` to `M+5, M+6, M+7, M+8`.
  have hA_x := NDP.alphaRename_nil (Ax := ZFAxP) (x := x) (y := M + 5)
    (φ := .ex y (.all z (.imp R1 (.eq z y))))
    (by simp [FOFormulaP.hasBound, FOFormulaP.ex, FOFormulaP.not, natEq, hxy, hxz,
          hR1hb x (by omega)])
    (by
      have h1 : M + 5 ≠ y := by omega
      have h2 : M + 5 ≠ z := by omega
      simp [FOFormulaP.usesVar, FOFormulaP.ex, FOFormulaP.not, natEq, h1, h2,
        hR1_big (M + 5) (by omega) (by omega)])
  have hsA1 : (FOFormulaP.ex y (.all z (.imp R1 (.eq z y)))).subst x (M + 5) =
      .ex y (.all z (.imp (R1.subst x (M + 5)) (.eq z y))) := by
    simp [FOFormulaP.subst, FOFormulaP.ex, FOFormulaP.not, Ne.symm hxy, Ne.symm hxz]
  rw [hsA1] at hA_x
  have hR1x_y : (R1.subst x (M + 5)).usesVar y = false :=
    FOFormulaP.usesVar_subst_ne (by omega) R1 hR1_y
  have hA_y := exAlphaNil (Ax := ZFAxP) (x := y) (y := M + 6)
    (φ := .all z (.imp (R1.subst x (M + 5)) (.eq z y)))
    (by simp [FOFormulaP.hasBound, natEq, hyz, FOFormulaP.hasBound_subst, hR1hb y (by omega)])
    (by
      have h1 : M + 6 ≠ y := by omega
      have h2 : M + 6 ≠ z := by omega
      simp [FOFormulaP.usesVar, natEq, h1, h2,
        FOFormulaP.usesVar_subst_ne (show M + 6 ≠ M + 5 by omega) R1 (hR1_big (M +
          6) (by omega) (by omega))])
  have hsA2 : (FOFormulaP.all z (.imp (R1.subst x (M + 5)) (.eq z y))).subst y (M + 6) =
      .all z (.imp (R1.subst x (M + 5)) (.eq z (M + 6))) := by
    simp [FOFormulaP.subst, Ne.symm hyz, FOFormulaP.subst_noop (y := M + 6) _ hR1x_y]
  rw [hsA2] at hA_y
  have hA_z := NDP.alphaRename_nil (Ax := ZFAxP) (x := z) (y := M + 7)
    (φ := .imp (R1.subst x (M + 5)) (.eq z (M + 6)))
    (by simp [FOFormulaP.hasBound, FOFormulaP.hasBound_subst, hR1hb z (by omega)])
    (by
      have h1 : M + 7 ≠ z := by omega
      have h2 : M + 7 ≠ M + 6 := by omega
      simp [FOFormulaP.usesVar, natEq, h1,
        FOFormulaP.usesVar_subst_ne (show M + 7 ≠ M + 5 by omega) R1 (hR1_big (M +
          7) (by omega) (by omega))])
  have hsA3 : (FOFormulaP.imp (R1.subst x (M + 5)) (.eq z (M + 6))).subst z (M + 7) =
      .imp ((R1.subst x (M + 5)).subst z (M + 7)) (.eq (M + 7) (M + 6)) := by
    have h1 : M + 6 ≠ z := by omega
    simp [FOFormulaP.subst, h1]
  rw [hsA3] at hA_z
  have hA := NDP.iffTrans hA_x (NDP.allCongr_nil (NDP.iffTrans hA_y (exCongrNil hA_z)))
  have hC_b := exAlphaNil (Ax := ZFAxP) (x := b) (y := M + 8)
    (φ := .all z (.iff (.mem z b) (.ex x (.and (.mem x a) R1))))
    (by
      simp [FOFormulaP.hasBound, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
        natEq,
          hbz, hbx, hR1hb b (by omega)])
    (by
      have h1 : M + 8 ≠ z := by omega
      have h2 : M + 8 ≠ b := by omega
      have h3 : M + 8 ≠ x := by omega
      have h4 : M + 8 ≠ a := by omega
      simp [FOFormulaP.usesVar, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
        natEq,
        h1, h2, h3, h4, hR1_big (M + 8) (by omega) (by omega)])
  have hsC1 : (FOFormulaP.all z (.iff (.mem z b) (.ex x (.and (.mem x a) R1)))).subst b (M + 8) =
      .all z (.iff (.mem z (M + 8)) (.ex x (.and (.mem x a) R1))) := by
    simp [FOFormulaP.subst, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
      Ne.symm hbz, Ne.symm hbx, hab, FOFormulaP.subst_noop (y := M + 8) _ hR1_b]
  rw [hsC1] at hC_b
  have hC_z := NDP.alphaRename_nil (Ax := ZFAxP) (x := z) (y := M + 7)
    (φ := .iff (.mem z (M + 8)) (.ex x (.and (.mem x a) R1)))
    (by
      simp [FOFormulaP.hasBound, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
        natEq,
          Ne.symm hxz, hR1hb z (by omega)])
    (by
      have h1 : M + 7 ≠ z := by omega
      have h2 : M + 7 ≠ M + 8 := by omega
      have h3 : M + 7 ≠ x := by omega
      have h4 : M + 7 ≠ a := by omega
      simp [FOFormulaP.usesVar, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex,
        natEq,
        h1, h3, h4, hR1_big (M + 7) (by omega) (by omega)])
  have hsC2 : (FOFormulaP.iff (.mem z (M + 8)) (.ex x (.and (.mem x a) R1))).subst z (M + 7) =
      .iff (.mem (M + 7) (M + 8)) (.ex x (.and (.mem x a) (R1.subst z (M + 7)))) := by
    have h1 : M + 8 ≠ z := by omega
    simp [FOFormulaP.subst, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.ex, h1,
      hxz, haz]
  rw [hsC2] at hC_z
  have hC_x := exAlphaNil (Ax := ZFAxP) (x := x) (y := M + 5)
    (φ := .and (.mem x a) (R1.subst z (M + 7)))
    (by simp [FOFormulaP.hasBound, FOFormulaP.and, FOFormulaP.not, FOFormulaP.hasBound_subst,
          hR1hb x (by omega)])
    (by
      have h1 : M + 5 ≠ x := by omega
      have h2 : M + 5 ≠ a := by omega
      simp [FOFormulaP.usesVar, FOFormulaP.and, FOFormulaP.not, natEq, h1, h2,
        FOFormulaP.usesVar_subst_ne (show M + 5 ≠ M + 7 by omega) R1 (hR1_big (M +
          5) (by omega) (by omega))])
  have hsC3 : (FOFormulaP.and (.mem x a) (R1.subst z (M + 7))).subst x (M + 5) =
      .and (.mem (M + 5) a) ((R1.subst x (M + 5)).subst z (M + 7)) := by
    have hcomm : (R1.subst z (M + 7)).subst x (M + 5) = (R1.subst x (M + 5)).subst z (M + 7) :=
      subst_comm (Ne.symm hxz) (show z ≠ M + 5 by omega) (show M + 7 ≠ x by omega) R1
    simp [FOFormulaP.subst, FOFormulaP.and, FOFormulaP.not, hax, hcomm]
  rw [hsC3] at hC_x
  have hC := NDP.iffTrans hC_b
    (exCongrNil (NDP.iffTrans hC_z (NDP.allCongr_nil (iffCongrG (NDP.iffRefl _) hC_x))))
  have hW2 : NDP ZFAxP [] (.iff (repShapeP a b x y z R1)
      (repShapeP a (M + 8) (M + 5) (M + 6) (M + 7) ((R1.subst x (M + 5)).subst z (M + 7)))) :=
    NDP.impCongr hA hC
  -- W3: move `a` and the reserved variables `0..3` away, apply `rep_core`, move back.
  have hR2hb : ∀ v, v < M + 20 → ((R1.subst x (M + 5)).subst z (M + 7)).hasBound v = false := by
    intro v hv; rw [FOFormulaP.hasBound_subst, FOFormulaP.hasBound_subst]; exact hR1hb v hv
  have hR2u : ∀ v, M < v → v < M + 20 → v ≠ M + 5 → v ≠ M + 7 →
      ((R1.subst x (M + 5)).subst z (M + 7)).usesVar v = false := fun v h1 h2 h3 h4 =>
    FOFormulaP.usesVar_subst_ne h4 _ (FOFormulaP.usesVar_subst_ne h3 _ (hR1_big v h1 h2))
  generalize (R1.subst x (M + 5)).subst z (M + 7) = R2 at hW2 hR2hb hR2u
  have hS0u : ∀ v, M < v → v < M + 20 → v ≠ M + 5 → v ≠ M + 6 → v ≠ M + 7 → v ≠ M + 8 →
      (repShapeP a (M + 8) (M + 5) (M + 6) (M + 7) R2).usesVar v = false :=
        fun v h1 h2 h3 h4 h5 h6 =>
    repShapeP_usesVar_false _ _ _ _ _ _ _ (by omega) h6 h3 h4 h5 (hR2u v h1 h2 h3 h5)
  have hS0hb : ∀ v, v < M + 20 → v ≠ M + 5 → v ≠ M + 6 → v ≠ M + 7 → v ≠ M + 8 →
      ∀ (S : FOFormulaP),
        S.hasBound v = (repShapeP a (M + 8) (M + 5) (M + 6) (M + 7) R2).hasBound v →
      S.hasBound v = false := by
    intro v hv h3 h4 h5 h6 S hS
    rw [hS, repShapeP_hasBound]
    simp [natEq, h3, h4, h5, h6, hR2hb v hv]
  -- the moved formula
  let A := M + 14
  let G := M + 10
  have hcore : NDP ZFAxP [] (repShapeP A (M + 8) (M + 5) (M + 6) (M + 7)
      (((((R2.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)).subst 3 (G + 3))) := by
    have hRa_hb : ∀ v, v < M + 20 →
        (((((R2.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)).subst 3 (G + 3)).hasBound v
          = false := by
      intro v hv
      simp only [FOFormulaP.hasBound_subst]; exact hR2hb v hv
    apply rep_core A (M + 8) (M + 5) (M + 6) (M + 7) _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    · -- usesVar 0
      refine FOFormulaP.usesVar_subst_ne (by omega) _ (FOFormulaP.usesVar_subst_ne (by omega) _
        (FOFormulaP.usesVar_subst_ne (by omega) _ (FOFormulaP.usesVar_subst_self (by omega) _ ?_)))
      rw [FOFormulaP.hasBound_subst]; exact hR2hb 0 (by omega)
    · refine FOFormulaP.usesVar_subst_ne (by omega) _ (FOFormulaP.usesVar_subst_ne (by omega) _
        (FOFormulaP.usesVar_subst_self (by omega) _ ?_))
      simp only [FOFormulaP.hasBound_subst]; exact hR2hb 1 (by omega)
    · refine FOFormulaP.usesVar_subst_ne (by omega) _ (FOFormulaP.usesVar_subst_self
        (by omega) _ ?_)
      simp only [FOFormulaP.hasBound_subst]; exact hR2hb 2 (by omega)
    · refine FOFormulaP.usesVar_subst_self (by omega) _ ?_
      simp only [FOFormulaP.hasBound_subst]; exact hR2hb 3 (by omega)
    · -- usesVar (M + 8)
      refine FOFormulaP.usesVar_subst_ne (by omega) _ (FOFormulaP.usesVar_subst_ne (by omega) _
        (FOFormulaP.usesVar_subst_ne (by omega) _ (FOFormulaP.usesVar_subst_ne (by omega) _
          (FOFormulaP.usesVar_subst_ne (by omega) _ (hR2u (M +
            8) (by omega) (by omega) (by omega) (by omega))))))
    · refine FOFormulaP.usesVar_subst_ne (by omega) _ (FOFormulaP.usesVar_subst_ne (by omega) _
        (FOFormulaP.usesVar_subst_ne (by omega) _ (FOFormulaP.usesVar_subst_ne (by omega) _
          (FOFormulaP.usesVar_subst_ne (by omega) _ (hR2u (M +
            6) (by omega) (by omega) (by omega) (by omega))))))
    · exact hRa_hb (M + 5) (by omega)
    · exact hRa_hb (M + 7) (by omega)
    · exact hRa_hb A (by omega)
  -- rewrite `hcore` as successive substitutions of `S0`
  have e_a : (repShapeP a (M + 8) (M + 5) (M + 6) (M + 7) R2).subst a A =
      repShapeP A (M + 8) (M + 5) (M + 6) (M + 7) (R2.subst a A) := by
    rw [repShapeP_subst _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      ite_eq_left rfl]
  have e_0 : (repShapeP A (M + 8) (M + 5) (M + 6) (M + 7) (R2.subst a A)).subst 0 G =
      repShapeP A (M + 8) (M + 5) (M + 6) (M + 7) ((R2.subst a A).subst 0 G) := by
    rw [repShapeP_subst _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      ite_eq_right (show A ≠ 0 by omega)]
  have e_1 : (repShapeP A (M + 8) (M + 5) (M + 6) (M + 7) ((R2.subst a A).subst 0 G)).subst 1 (G +
    1) =
      repShapeP A (M + 8) (M + 5) (M + 6) (M + 7) (((R2.subst a A).subst 0 G).subst 1 (G + 1)) := by
    rw [repShapeP_subst _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      ite_eq_right (show A ≠ 1 by omega)]
  have e_2 : (repShapeP A (M + 8) (M + 5) (M + 6) (M + 7)
      (((R2.subst a A).subst 0 G).subst 1 (G + 1))).subst 2 (G + 2) =
      repShapeP A (M + 8) (M + 5) (M + 6) (M + 7)
        ((((R2.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)) := by
    rw [repShapeP_subst _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      ite_eq_right (show A ≠ 2 by omega)]
  have e_3 : (repShapeP A (M + 8) (M + 5) (M + 6) (M + 7)
      ((((R2.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2))).subst 3 (G + 3) =
      repShapeP A (M + 8) (M + 5) (M + 6) (M + 7)
        (((((R2.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)).subst 3 (G + 3)) := by
    rw [repShapeP_subst _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      ite_eq_right (show A ≠ 3 by omega)]
  rw [← e_3, ← e_2, ← e_1, ← e_0, ← e_a] at hcore
  generalize hS0 : repShapeP a (M + 8) (M + 5) (M + 6) (M + 7) R2 = S0 at hcore hS0u hS0hb
  -- usesVar facts on the intermediate formulas
  have hS0A : S0.usesVar A = false := by
    exact hS0u A (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hu : ∀ k, k < 4 → S0.usesVar (G + k) = false := fun k hk => by
    exact hS0u (G + k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hSa_u : ∀ k, k < 4 → (S0.subst a A).usesVar (G + k) = false := fun k hk =>
    FOFormulaP.usesVar_subst_ne (by omega) _ (hu k hk)
  have hS1_u : ∀ k, 1 ≤ k → k < 4 → ((S0.subst a A).subst 0 G).usesVar (G + k) = false :=
    fun k h1 h2 =>
    FOFormulaP.usesVar_subst_ne (by omega) _ (hSa_u k h2)
  have hS2_u : ∀ k, 2 ≤ k → k < 4 →
      (((S0.subst a A).subst 0 G).subst 1 (G + 1)).usesVar (G + k) = false := fun k h1 h2 =>
    FOFormulaP.usesVar_subst_ne (by omega) _ (hS1_u k (by omega) h2)
  have hS3_u : ((((S0.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)).usesVar (G + 3) =
    false :=
    FOFormulaP.usesVar_subst_ne (by omega) _ (hS2_u 3 (by omega) (by omega))
  have hbS : ∀ v, v < M + 20 → v ≠ M + 5 → v ≠ M + 6 → v ≠ M + 7 → v ≠ M + 8 →
      (((((S0.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)).subst 3 (G + 3)).hasBound v =
        false ∧
      ((((S0.subst a A).subst 0 G).subst 1 (G + 1)).subst 2 (G + 2)).hasBound v = false ∧
      (((S0.subst a A).subst 0 G).subst 1 (G + 1)).hasBound v = false ∧
      ((S0.subst a A).subst 0 G).hasBound v = false ∧
      (S0.subst a A).hasBound v = false := by
    intro v hv h3 h4 h5 h6
    have h0 := hS0hb v hv h3 h4 h5 h6 S0 rfl
    simp only [FOFormulaP.hasBound_subst]
    exact ⟨h0, h0, h0, h0, h0⟩
  -- back-substitution
  have b3 :=
    ndInst (Γ := []) (x := G + 3) (y := 3) (hbS (G +
    3) (by omega) (by omega) (by omega) (by omega) (by omega)).1
    (hbS 3 (by omega) (by omega) (by omega) (by omega) (by omega)).1 hcore
  rw [FOFormulaP.subst_subst_cancel _ hS3_u] at b3
  have b2 :=
    ndInst (Γ := []) (x := G + 2) (y := 2) (hbS (G +
    2) (by omega) (by omega) (by omega) (by omega) (by omega)).2.1
    (hbS 2 (by omega) (by omega) (by omega) (by omega) (by omega)).2.1 b3
  rw [FOFormulaP.subst_subst_cancel _ (hS2_u 2 (by omega) (by omega))] at b2
  have b1 :=
    ndInst (Γ := []) (x := G + 1) (y := 1) (hbS (G +
    1) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.1
    (hbS 1 (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.1 b2
  rw [FOFormulaP.subst_subst_cancel _ (hS1_u 1 (by omega) (by omega))] at b1
  have hbG0 : ((S0.subst a A).subst 0 G).hasBound G = false :=
    (hbS G (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.1
  have hb00 : ((S0.subst a A).subst 0 G).hasBound 0 = false :=
    (hbS 0 (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.1
  have b0 := ndInst (Γ := []) (x := G) (y := 0) hbG0 hb00 b1
  have hSa_u0 : (FOFormulaP.subst a A S0).usesVar G = false := by
    have h := hSa_u 0 (by omega)
    simp only [Nat.add_zero] at h
    exact h
  rw [FOFormulaP.subst_subst_cancel _ hSa_u0] at b0
  have ba :=
    ndInst (Γ := []) (x := A) (y := a) (hbS A (by omega) (by omega) (by omega) (by omega)
    (by omega)).2.2.2.2
    (hbS a (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2 b0
  rw [FOFormulaP.subst_subst_cancel _ hS0A] at ba
  rw [← hS0] at ba
  exact NDP.weakenNil (ndIffMPR hW1 (ndIffMPR hW2 ba))

def exMonoG {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {x : Nat} {A B : FOFormulaP}
    (hΓ : ∀ ψ ∈ Γ, ψ.hasFree x = false)
    (himp : NDP Ax Γ (.all x (.imp A B))) (hex : NDP Ax Γ (.ex x A)) : NDP Ax Γ (.ex x B) := by
  refine NDP.notI (NDP.notE (NDP.weaken1 hex) (NDP.allI_free (fun ψ hψ => ?_) (NDP.notI ?_)))
  · cases hψ with
    | head => simp [FOFormulaP.hasFree, natEq_self]
    | tail _ ht => exact hΓ ψ ht
  · exact NDP.notE (NDP.allE_same_any NDP.hyp1)
      (.impE (NDP.allE_same_any (NDP.weaken1 (NDP.weaken1 himp))) NDP.hyp0)


def sepStmt : SepStmtP := by
  intro Γ a b z φ hab haz hbz hφb hφz
  let x := a + b + z + φ.freshVar + 1
  have hxdef : x = a + b + z + φ.freshVar + 1 := rfl
  have hφx : φ.usesVar x = false := FOFormulaP.usesVar_of_ge_freshVar φ (by omega)
  have hφy : φ.usesVar (x + 1) = false := FOFormulaP.usesVar_of_ge_freshVar φ (by omega)
  have hxa : x ≠ a := by omega
  have hxb : x ≠ b := by omega
  have hxz : x ≠ z := by omega
  have hya : x + 1 ≠ a := by omega
  have hyb : x + 1 ≠ b := by omega
  have hyz : x + 1 ≠ z := by omega
  have hφxhb : (φ.subst z x).hasBound x = false := by
    rw [FOFormulaP.hasBound_subst]; exact FOFormulaP.hasBound_eq_false_of_usesVar hφx
  have hφxhbz : (φ.subst z x).hasBound z = false := by
    rw [FOFormulaP.hasBound_subst]; exact hφz
  have hφx_b : (φ.subst z x).usesVar b = false := FOFormulaP.usesVar_subst_ne (Ne.symm hxb) φ hφb
  have hφx_y : (φ.subst z x).usesVar (x + 1) = false := FOFormulaP.usesVar_subst_ne (by omega) φ hφy
  have hrep := repStmt [] a b x (x + 1) z (.and (.eq x z) (φ.subst z x))
    hab (Ne.symm hxa) (Ne.symm hya) haz (Ne.symm hxb) (Ne.symm hyb) hbz
    (by omega) hxz (by omega)
    (by simp [FOFormulaP.usesVar, FOFormulaP.and, FOFormulaP.not, natEq, Ne.symm hxb, hbz, hφx_b])
    (by simp [FOFormulaP.usesVar, FOFormulaP.and, FOFormulaP.not, natEq, hyz, hφx_y])
    (by simp [FOFormulaP.hasBound, FOFormulaP.and, FOFormulaP.not, hφxhb])
    (by simp [FOFormulaP.hasBound, FOFormulaP.and, FOFormulaP.not, hφxhbz])
  -- antecedent `∀ x ∃ y ∀ z (R → z = y)` with witness `y := x`
  have hant :
    NDP ZFAxP [] (.all x (.ex (x + 1) (.all z (.imp (.and (.eq x z) (φ.subst z x)) (.eq z (x +
    1)))))) := by
    refine NDP.allI rfl ?_
    have hb1 :
      (FOFormulaP.all z (.imp (.and (.eq x z) (φ.subst z x)) (.eq z (x + 1)))).hasBound (x + 1) =
      false := by
      simp [FOFormulaP.hasBound, FOFormulaP.and, FOFormulaP.not, natEq, hyz,
        FOFormulaP.hasBound_subst, FOFormulaP.hasBound_eq_false_of_usesVar hφy]
    have hb2 : (FOFormulaP.all z (.imp (.and (.eq x z) (φ.subst z x)) (.eq z (x + 1)))).hasBound x =
      false := by
      simp [FOFormulaP.hasBound, FOFormulaP.and, FOFormulaP.not, natEq, hxz, hφxhb]
    refine NDP.exI hb1 hb2 ?_
    have hs : (FOFormulaP.all z (.imp (.and (.eq x z) (φ.subst z x)) (.eq z (x + 1)))).subst (x +
      1) x =
        .all z (.imp (.and (.eq x z) (φ.subst z x)) (.eq z x)) := by
      simp [FOFormulaP.subst, FOFormulaP.and, FOFormulaP.not, Ne.symm hyz,
        FOFormulaP.subst_noop (y := x) _ hφx_y]
    rw [hs]
    exact NDP.allI rfl (.impI (NDP.eqSymm (NDP.andEL NDP.hyp0)))
  have hcon := NDP.impE hrep hant
  -- `∃ x (x ∈ a ∧ (x = z ∧ φ[z:=x])) ↔ (z ∈ a ∧ φ)`
  have hkey : NDP ZFAxP [] (.iff (.ex x (.and (.mem x a) (.and (.eq x z) (φ.subst z x))))
      (.and (.mem z a) φ)) := by
    refine NDP.iffI (.impI ?_) (.impI ?_)
    · refine NDP.exE_free (fun ψ hψ => ?_) ?_ NDP.hyp0 ?_
      · cases hψ with
        | head => simp [FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not, natEq_self]
        | tail _ ht => cases ht
      · simp [FOFormulaP.hasFree, FOFormulaP.and, FOFormulaP.not, natEq, hxz, hxa,
          FOFormulaP.hasFree_eq_false_of_usesVar hφx]
      · have heq : NDP ZFAxP [FOFormulaP.and (.mem x a) (.and (.eq x z) (φ.subst z x)),
            .ex x (.and (.mem x a) (.and (.eq x z) (φ.subst z x)))] (.eq x z) :=
          NDP.andEL (NDP.andER NDP.hyp0)
        have hmem : NDP ZFAxP [FOFormulaP.and (.mem x a) (.and (.eq x z) (φ.subst z x)),
            .ex x (.and (.mem x a) (.and (.eq x z) (φ.subst z x)))] (.mem x a) := NDP.andEL NDP.hyp0
        have hφ' : NDP ZFAxP [FOFormulaP.and (.mem x a) (.and (.eq x z) (φ.subst z x)),
            .ex x (.and (.mem x a) (.and (.eq x z) (φ.subst z x)))] (φ.subst z x) :=
          NDP.andER (NDP.andER NDP.hyp0)
        have hφ'' := NDP.eqSubst (x := x) (y := z) hφxhb hφxhbz heq hφ'
        rw [FOFormulaP.subst_subst_cancel φ hφx] at hφ''
        exact NDP.andI (NDP.eqMemLE heq hmem) hφ''
    · have hb1 : (FOFormulaP.and (.mem x a) (.and (.eq x z) (φ.subst z x))).hasBound x = false := by
        simp [FOFormulaP.hasBound, FOFormulaP.and, FOFormulaP.not, hφxhb]
      have hb2 : (FOFormulaP.and (.mem x a) (.and (.eq x z) (φ.subst z x))).hasBound z = false := by
        simp [FOFormulaP.hasBound, FOFormulaP.and, FOFormulaP.not, hφxhbz]
      refine NDP.exI hb1 hb2 ?_
      have hs : (FOFormulaP.and (.mem x a) (.and (.eq x z) (φ.subst z x))).subst x z =
          .and (.mem z a) (.and (.eq z z) φ) := by
        simp [FOFormulaP.subst, FOFormulaP.and, FOFormulaP.not, Ne.symm hxa,
          FOFormulaP.subst_subst_cancel φ hφx]
      rw [hs]
      exact NDP.andI (NDP.andEL NDP.hyp0) (NDP.andI (.eqRefl z) (NDP.andER NDP.hyp0))
  have hfin := ndIffMP (exCongrNil (NDP.allCongr_nil (iffCongrG (NDP.iffRefl _) hkey))) hcon
  exact NDP.weakenNil hfin
end RepSep


def basicSetsKitP : BasicSetsKitP where
  ext := fun _Γ a b z hza hzb =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      ((_root_.OpenTuring.Theory.ZF.ORear.basicSetsKit).ext [] a b z hza hzb))
  sep := sepStmt
  rep := repStmt
  pow := fun _Γ a p z t h1 h2 h3 h4 h5 h6 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      ((_root_.OpenTuring.Theory.ZF.ORear.basicSetsKit).pow [] a p z t h1 h2 h3 h4 h5 h6))
  union := fun _Γ a u z y h1 h2 h3 h4 h5 h6 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      ((_root_.OpenTuring.Theory.ZF.ORear.basicSetsKit).union [] a u z y h1 h2 h3 h4 h5 h6))
  empty := fun _Γ e z hez =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      ((_root_.OpenTuring.Theory.ZF.ORear.basicSetsKit).empty [] e z hez))
  pair := fun _Γ s x y z h1 h2 h3 h4 h5 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      ((_root_.OpenTuring.Theory.ZF.ORear.basicSetsKit).pair [] s x y z h1 h2 h3 h4 h5))
  inf := fun _Γ x y a z b h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      ((_root_.OpenTuring.Theory.ZF.ORear.basicSetsKit).inf
      [] x y a z b h1 h2 h3 h4 h5 h6 h7 h8 h9 h10))

end OpenTuring.Theory.ZF.ORear.Internal.Hull
