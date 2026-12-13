module
public import OpenTuring.Calculus.CGB2.Emitter
public import OpenTuring.ClassicalProof.Arithmetic.CertificateVerification

@[expose] public section
namespace OpenTuring.Calculus.CGB2.Emitter
open FirstOrder FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.Calculus.CGB2.Primitive
open OpenTuring.Encoding.Pairing.Cantor
open OpenTuring.Calculus.CGB2 (cF cI cQ cM cE)

variable {A : Type} [L_arith.Structure A]

/-- Interpret the existing symbolic emitter expressions in a PA model. -/
noncomputable def Expr.evalA (ρ : Nat → A) : Expr → A
  | .lit n => ofNatA A n
  | .input i => ρ i
  | .pair a b => pairC A (a.evalA ρ) (b.evalA ρ)
  | .first a => fstC A (a.evalA ρ)
  | .second a => sndC A (a.evalA ρ)
  | .scaled a => mulA A (ofNatA A 4) (a.evalA ρ)
  | .add a n => addA A (a.evalA ρ) (ofNatA A n)

noncomputable def Registers.evaluateA (ρ : Nat → A) (r : Registers Expr) : Registers A :=
  ⟨r.top.evalA ρ, r.stack.evalA ρ⟩

noncomputable def executeOpA : Op → Registers A → Registers A
  | .push, r => ⟨zeroA A, pairC A r.top r.stack⟩
  | .imp, r => ⟨cISwA A (fstC A r.stack) r.top, sndC A r.stack⟩
  | .inc, r => ⟨succA A r.top, r.stack⟩

noncomputable def executeA (ops : List Op) (r : Registers A) : Registers A :=
  ops.foldl (fun s op => executeOpA op s) r

variable (hPA : A ⊨ PA)
include hPA

private theorem pairZero : pairC A (zeroA A) (zeroA A) = zeroA A :=
  (pa_cPair_eq_zero_iff hPA _ _).mpr ⟨rfl, rfl⟩

@[simp] theorem evalA_pairExpr (ρ : Nat → A) (a b : Expr) :
    (pairExpr a b).evalA ρ = pairC A (a.evalA ρ) (b.evalA ρ) := by
  cases a <;> cases b <;> simp [pairExpr, Expr.evalA]
  split <;> simp_all [Expr.evalA, pairZero hPA, pa_ofNat_zero]

@[simp] theorem evalA_firstExpr (ρ : Nat → A) (a : Expr) :
    (firstExpr a).evalA ρ = fstC A (a.evalA ρ) := by
  have zero : fstC A (zeroA A) = zeroA A := by
    simpa only [pairZero hPA] using pa_fstC_pairC hPA (zeroA A) (zeroA A)
  cases a <;> simp [firstExpr, Expr.evalA, pa_fstC_pairC hPA]
  split <;> simp_all [Expr.evalA, pa_ofNat_zero]

@[simp] theorem evalA_secondExpr (ρ : Nat → A) (a : Expr) :
    (secondExpr a).evalA ρ = sndC A (a.evalA ρ) := by
  have zero : sndC A (zeroA A) = zeroA A := by
    simpa only [pairZero hPA] using pa_sndC_pairC hPA (zeroA A) (zeroA A)
  cases a <;> simp [secondExpr, Expr.evalA, pa_sndC_pairC hPA]
  split <;> simp_all [Expr.evalA, pa_ofNat_zero]

@[simp] theorem evalA_addExpr (ρ : Nat → A) (a : Expr) (n : Nat) :
    (addExpr a n).evalA ρ = addA A (a.evalA ρ) (ofNatA A n) := by
  cases a <;> simp [addExpr, Expr.evalA, pa_ofNat_add hPA, pa_add_assoc hPA]
  all_goals split <;> simp_all [Expr.evalA, (basicLaws_of_model hPA).add_zero, pa_ofNat_zero]

@[simp] theorem evalA_tagExpr (ρ : Nat → A) (tag : Nat) (a b : Expr) :
    (tagExpr tag a b).evalA ρ =
      addA A (mulA A (ofNatA A 4) (pairC A (a.evalA ρ) (b.evalA ρ))) (ofNatA A tag) := by
  simp [tagExpr, Expr.evalA, evalA_pairExpr hPA, evalA_addExpr hPA]

theorem symbolicOp_soundA (ρ : Nat → A) (op : Op) (r : Registers Expr) :
    (symbolicOp op r).evaluateA ρ = executeOpA op (r.evaluateA ρ) := by
  cases op <;>
    simp [symbolicOp, executeOpA, Registers.evaluateA, Expr.evalA, cISwA, evalA_pairExpr hPA,
      evalA_firstExpr hPA, evalA_secondExpr hPA, evalA_tagExpr hPA, evalA_addExpr hPA,
      show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero, pa_ofNat_zero]

theorem symbolic_soundA (ρ : Nat → A) (ops : List Op) (r : Registers Expr) :
    (symbolic ops r).evaluateA ρ = executeA ops (r.evaluateA ρ) := by
  induction ops generalizing r with
  | nil => rfl
  | cons op rest ih =>
    simp only [symbolic, executeA, List.foldl_cons] at *
    rw [ih, symbolicOp_soundA hPA]

theorem evalA_formula_independent (f : Formula) (ρ σ : Nat → A) :
    (Formula.expr f).evalA ρ = (Formula.expr f).evalA σ := by
  induction f <;> simp_all [Formula.expr, Expr.evalA, evalA_tagExpr hPA]

private theorem triangle_ofNat (n : Nat) : triA A (ofNatA A n) = ofNatA A (triangle n) := by
  induction n with
  | zero => exact pa_tri_zero hPA
  | succ n ih =>
    simp only [pa_ofNat_succ, pa_tri_succ hPA, ih, triangle]
    exact pa_ofNat_add hPA (triangle n) (n + 1)

private theorem pair_ofNat (x y : Nat) :
    pairC A (ofNatA A x) (ofNatA A y) = ofNatA A (pair x y) := by
  rw [pairC, cPairA, pa_ofNat_add hPA, Nat.add_comm y x, triangle_ofNat hPA,
    pa_ofNat_add hPA, pair_as_triangle]

/-- Interpret the emitter's expression for a formula as the standard quotation of its exact native code. -/
theorem evalA_formula_ofNat (ρ : Nat → A) (f : Formula) :
    (Formula.expr f).evalA ρ = ofNatA A f.code := by
  induction f <;>
    simp [Formula.expr, Formula.code, Expr.evalA, cF, cI, cQ, cM, cE, evalA_tagExpr hPA,
      *, pair_ofNat hPA, pa_ofNat_add hPA, pa_ofNat_mul hPA]

theorem implication_ofNat (a b : Nat) :
    cISwA A (ofNatA A a) (ofNatA A b) = ofNatA A (cI a b) := by
  rw [cISwA, pair_ofNat hPA, pa_ofNat_mul hPA, pa_ofNat_add hPA]
  rfl

end OpenTuring.Calculus.CGB2.Emitter
