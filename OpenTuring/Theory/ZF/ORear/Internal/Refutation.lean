/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Calculus.ORear.Codes
public import OpenTuring.ClassicalProof.Arithmetic.PairingTerms

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal

open OpenTuring.ClassicalProof OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.PAM

/-- Symbolic `PairingTerm` constructors mirroring `zfEq..axInf`. -/
def pzEq (x y : PairingTerm) : PairingTerm := .pair (.pair x y) (.const 0)
/-- Symbolic `PairingTerm` for `zfMem`. -/
def pzMem (x y : PairingTerm) : PairingTerm := .pair (.pair x y) (.const 1)
/-- Symbolic `PairingTerm` for `zfImp`. -/
def pzImp (φ ψ : PairingTerm) : PairingTerm := .pair (.pair φ ψ) (.const 2)
/-- Symbolic `PairingTerm` for `zfNot`. -/
def pzNot (φ : PairingTerm) : PairingTerm := .pair φ (.const 3)
/-- Symbolic `PairingTerm` for `zfAll`. -/
def pzAll (x φ : PairingTerm) : PairingTerm := .pair (.pair x φ) (.const 4)
/-- Symbolic `PairingTerm` for `zfEx`. -/
def pzEx (x φ : PairingTerm) : PairingTerm := pzNot (pzAll x (pzNot φ))
/-- Symbolic `PairingTerm` for `zfAnd`. -/
def pzAnd (φ ψ : PairingTerm) : PairingTerm := pzNot (pzImp φ (pzNot ψ))
/-- Symbolic `PairingTerm` for `axB1`. -/
def pzB1 (φ ψ χ : PairingTerm) : PairingTerm := pzImp (pzImp φ ψ) (pzImp (pzImp ψ χ) (pzImp φ χ))
/-- Symbolic `PairingTerm` for `axB2`. -/
def pzB2 (φ : PairingTerm) : PairingTerm := pzImp (pzImp (pzNot φ) φ) φ
/-- Symbolic `PairingTerm` for `axB3`. -/
def pzB3 (φ ψ : PairingTerm) : PairingTerm := pzImp φ (pzImp (pzNot φ) ψ)
/-- Symbolic `PairingTerm` for `axB4`. -/
def pzB4 (x φ ψ : PairingTerm) : PairingTerm :=
  pzImp (pzAll x (pzImp φ ψ)) (pzImp (pzAll x φ) (pzAll x ψ))
/-- Symbolic `PairingTerm` for `axB6a`. -/
def pzB6a (x y z : PairingTerm) : PairingTerm :=
  pzAnd (pzImp (pzEq x y) (pzAll z (pzEq x y))) (pzImp (pzMem x y) (pzAll z (pzMem x y)))
/-- Symbolic `PairingTerm` for `axB6b`. -/
def pzB6b (x y φ : PairingTerm) : PairingTerm := pzImp (pzAll x (pzAll y φ)) (pzAll y (pzAll x φ))
/-- Symbolic `PairingTerm` for `axB6c`. -/
def pzB6c (x φ : PairingTerm) : PairingTerm := pzImp (pzEx x (pzAll x φ)) φ
/-- Symbolic `PairingTerm` for `axB7`. -/
def pzB7 (x y : PairingTerm) : PairingTerm := pzEx x (pzEq x y)
/-- Symbolic `PairingTerm` for `axB8a`. -/
def pzB8a (x y z : PairingTerm) : PairingTerm := pzImp (pzEq x y) (pzImp (pzEq x z) (pzEq y z))
/-- Symbolic `PairingTerm` for `axB8b`. -/
def pzB8b (x y z : PairingTerm) : PairingTerm := pzImp (pzEq x y) (pzImp (pzMem x z) (pzMem y z))
/-- Symbolic `PairingTerm` for `axB8c`. -/
def pzB8c (x y z : PairingTerm) : PairingTerm := pzImp (pzEq x y) (pzImp (pzMem z x) (pzMem z y))
/-- Symbolic `PairingTerm` for `axExt`. -/
def pzExt : PairingTerm :=
  pzImp
    (pzAll (.const 2)
      (pzAnd (pzImp (pzMem (.const 2) (.const 0)) (pzMem (.const 2) (.const 1)))
        (pzImp (pzMem (.const 2) (.const 1)) (pzMem (.const 2) (.const 0)))))
    (pzEq (.const 0) (.const 1))
/-- Symbolic `PairingTerm` for `axRepRhs`. -/
def pzRepRhs (φ : PairingTerm) : PairingTerm :=
  pzEx (.const 3) (pzAnd (pzMem (.const 3) (.const 0)) (pzAll (.const 1) φ))
/-- Symbolic `PairingTerm` for `axRep`. -/
def pzRep (φ : PairingTerm) : PairingTerm :=
  pzImp
    (pzAll (.const 3)
      (pzEx (.const 1)
        (pzAll (.const 2) (pzImp (pzAll (.const 1) φ) (pzEq (.const 2) (.const 1))))))
    (pzEx (.const 1)
      (pzAll (.const 2)
        (pzAnd (pzImp (pzMem (.const 2) (.const 1)) (pzRepRhs φ))
          (pzImp (pzRepRhs φ) (pzMem (.const 2) (.const 1))))))
/-- Symbolic `PairingTerm` for `axPow`. -/
def pzPow : PairingTerm :=
  pzEx (.const 1)
    (pzAll (.const 2)
      (pzImp (pzAll (.const 3) (pzImp (pzMem (.const 3) (.const 2)) (pzMem (.const 3) (.const 0))))
        (pzMem (.const 2) (.const 1))))
/-- Symbolic `PairingTerm` for `axUni`. -/
def pzUni : PairingTerm :=
  pzEx (.const 1)
    (pzAll (.const 2)
      (pzImp (pzEx (.const 3) (pzAnd (pzMem (.const 2) (.const 3)) (pzMem (.const 3) (.const 0))))
        (pzMem (.const 2) (.const 1))))
/-- Symbolic `PairingTerm` for `axInfSingleton`. -/
def pzInfSingleton : PairingTerm :=
  pzAll (.const 1)
    (pzAnd (pzImp (pzMem (.const 1) (.const 2)) (pzEq (.const 1) (.const 0)))
      (pzImp (pzEq (.const 1) (.const 0)) (pzMem (.const 1) (.const 2))))
/-- Symbolic `PairingTerm` for `axInf`. -/
def pzInf : PairingTerm :=
  pzEx (.const 1)
    (pzAnd (pzMem (.const 0) (.const 1))
      (pzAll (.const 0)
        (pzImp (pzMem (.const 0) (.const 1))
          (pzEx (.const 2) (pzAnd (pzMem (.const 2) (.const 1)) pzInfSingleton)))))

/-- Validity of step `i = .var 3` (with formula code `w = .var 4`) in a $\beta$-coded `ZFProvable`
derivation `(c = .var 1, d = .var 2)`. -/
def paIsZFStep : PAFormula :=
  paDisjList
    [ (pzEq (.const 0) (.const 0)).eqFormula (.var 4) 10
    , .ex 5 (.ex 6 (.ex 8 (.ex 9
        (.and (paLt (.var 8) (.var 3))
          (.and (paLt (.var 9) (.var 3))
            (.and (paBetaEq (.var 1) (.var 2) (.var 8) (.var 5))
              (.and (paBetaEq (.var 1) (.var 2) (.var 9) (.var 6))
                ((pzImp (.var 5) (.var 4)).eqFormula (.var 6) 10))))))))
    , .ex 5 (.ex 6 (.ex 8
        (.and (paLt (.var 8) (.var 3))
          (.and (paBetaEq (.var 1) (.var 2) (.var 8) (.var 6))
            ((pzAll (.var 5) (.var 6)).eqFormula (.var 4) 10)))))
    , .ex 5 (.ex 6 (.ex 7 ((pzB1 (.var 5) (.var 6) (.var 7)).eqFormula (.var 4) 10)))
    , .ex 5 ((pzB2 (.var 5)).eqFormula (.var 4) 10)
    , .ex 5 (.ex 6 ((pzB3 (.var 5) (.var 6)).eqFormula (.var 4) 10))
    , .ex 5 (.ex 6 (.ex 7 ((pzB4 (.var 5) (.var 6) (.var 7)).eqFormula (.var 4) 10)))
    , .ex 5 (.ex 6 (.ex 7
        (.and (paNe (.var 5) (.var 7))
          (.and (paNe (.var 7) (.var 6))
            ((pzB6a (.var 5) (.var 6) (.var 7)).eqFormula (.var 4) 10)))))
    , .ex 5 (.ex 6 (.ex 7 ((pzB6b (.var 5) (.var 6) (.var 7)).eqFormula (.var 4) 10)))
    , .ex 5 (.ex 6 ((pzB6c (.var 5) (.var 6)).eqFormula (.var 4) 10))
    , .ex 5 (.ex 6 ((pzB7 (.var 5) (.var 6)).eqFormula (.var 4) 10))
    , .ex 5 (.ex 6 (.ex 7 ((pzB8a (.var 5) (.var 6) (.var 7)).eqFormula (.var 4) 10)))
    , .ex 5 (.ex 6 (.ex 7 ((pzB8b (.var 5) (.var 6) (.var 7)).eqFormula (.var 4) 10)))
    , .ex 5 (.ex 6 (.ex 7 ((pzB8c (.var 5) (.var 6) (.var 7)).eqFormula (.var 4) 10)))
    , pzExt.eqFormula (.var 4) 10
    , .ex 5 ((pzRep (.var 5)).eqFormula (.var 4) 10)
    , pzPow.eqFormula (.var 4) 10
    , pzUni.eqFormula (.var 4) 10
    , pzInf.eqFormula (.var 4) 10 ]

/-- Closed $\Sigma_1^0$ $\mathcal{L}_{\mathrm{PA}}$-sentence asserting `ZFInconsistent`
($\mathrm{ZF} \vdash v_0 \in v_0$). -/
def paZFInconsistent : PAFormula :=
  .ex 0 (.ex 1 (.ex 2
    (.and
      (.all 3 (.imp (paLe (.var 3) (.var 0))
        (.ex 4 (.and (paBetaEq (.var 1) (.var 2) (.var 3) (.var 4)) paIsZFStep))))
      (.ex 4
        (.and (paBetaEq (.var 1) (.var 2) (.var 0) (.var 4))
          ((pzMem (.const 0) (.const 0)).eqFormula (.var 4) 10))))))

section ZFInternal
variable {M : Type*} [PAStructure M] [PAModel M]
open PAM OpenTuring.Calculus.ORear

@[simp] theorem mPair_natCast (x y : ℕ) :
    mPair (x : PAM M) (y : PAM M) = (cantorPair x y : PAM M) := by
  apply mul_left_cancel_pam two_ne_zero_pam
  rw [two_mul_mPair, cantorPair_eq]
  have h := congrArg (Nat.cast (R := PAM M)) (OpenTuring.Encoding.Pairing.Cantor.pair_double y x).symm
  simpa [Nat.cast_add, Nat.cast_mul, add_comm] using h

noncomputable def mZfEq (x y : PAM M) : PAM M := mPair (mPair x y) 0
noncomputable def mZfMem (x y : PAM M) : PAM M := mPair (mPair x y) 1
noncomputable def mZfImp (φ ψ : PAM M) : PAM M := mPair (mPair φ ψ) 2
noncomputable def mZfNot (φ : PAM M) : PAM M := mPair φ 3
noncomputable def mZfAll (x φ : PAM M) : PAM M := mPair (mPair x φ) 4
noncomputable def mZfEx (x φ : PAM M) : PAM M := mZfNot (mZfAll x (mZfNot φ))
noncomputable def mZfAnd (φ ψ : PAM M) : PAM M := mZfNot (mZfImp φ (mZfNot ψ))

noncomputable def mAxB1 (φ ψ χ : PAM M) : PAM M :=
  mZfImp (mZfImp φ ψ) (mZfImp (mZfImp ψ χ) (mZfImp φ χ))
noncomputable def mAxB2 (φ : PAM M) : PAM M := mZfImp (mZfImp (mZfNot φ) φ) φ
noncomputable def mAxB3 (φ ψ : PAM M) : PAM M := mZfImp φ (mZfImp (mZfNot φ) ψ)
noncomputable def mAxB4 (x φ ψ : PAM M) : PAM M :=
  mZfImp (mZfAll x (mZfImp φ ψ)) (mZfImp (mZfAll x φ) (mZfAll x ψ))
noncomputable def mAxB6a (x y z : PAM M) : PAM M :=
  mZfAnd (mZfImp (mZfEq x y) (mZfAll z (mZfEq x y)))
    (mZfImp (mZfMem x y) (mZfAll z (mZfMem x y)))
noncomputable def mAxB6b (x y φ : PAM M) : PAM M :=
  mZfImp (mZfAll x (mZfAll y φ)) (mZfAll y (mZfAll x φ))
noncomputable def mAxB6c (x φ : PAM M) : PAM M := mZfImp (mZfEx x (mZfAll x φ)) φ
noncomputable def mAxB7 (x y : PAM M) : PAM M := mZfEx x (mZfEq x y)
noncomputable def mAxB8a (x y z : PAM M) : PAM M :=
  mZfImp (mZfEq x y) (mZfImp (mZfEq x z) (mZfEq y z))
noncomputable def mAxB8b (x y z : PAM M) : PAM M :=
  mZfImp (mZfEq x y) (mZfImp (mZfMem x z) (mZfMem y z))
noncomputable def mAxB8c (x y z : PAM M) : PAM M :=
  mZfImp (mZfEq x y) (mZfImp (mZfMem z x) (mZfMem z y))

noncomputable def mAxExt : PAM M :=
  mZfImp
    (mZfAll 2 (mZfAnd (mZfImp (mZfMem 2 0) (mZfMem 2 1)) (mZfImp (mZfMem 2 1) (mZfMem 2 0))))
    (mZfEq 0 1)

noncomputable def mAxRepRhs (φ : PAM M) : PAM M :=
  mZfEx 3 (mZfAnd (mZfMem 3 0) (mZfAll 1 φ))

noncomputable def mAxRep (φ : PAM M) : PAM M :=
  mZfImp
    (mZfAll 3 (mZfEx 1 (mZfAll 2 (mZfImp (mZfAll 1 φ) (mZfEq 2 1)))))
    (mZfEx 1 (mZfAll 2
      (mZfAnd (mZfImp (mZfMem 2 1) (mAxRepRhs φ)) (mZfImp (mAxRepRhs φ) (mZfMem 2 1)))))

noncomputable def mAxPow : PAM M :=
  mZfEx 1 (mZfAll 2 (mZfImp (mZfAll 3 (mZfImp (mZfMem 3 2) (mZfMem 3 0))) (mZfMem 2 1)))

noncomputable def mAxUni : PAM M :=
  mZfEx 1 (mZfAll 2 (mZfImp (mZfEx 3 (mZfAnd (mZfMem 2 3) (mZfMem 3 0))) (mZfMem 2 1)))

noncomputable def mAxInfSingleton : PAM M :=
  mZfAll 1 (mZfAnd (mZfImp (mZfMem 1 2) (mZfEq 1 0)) (mZfImp (mZfEq 1 0) (mZfMem 1 2)))

noncomputable def mAxInf : PAM M :=
  mZfEx 1
    (mZfAnd (mZfMem 0 1)
      (mZfAll 0 (mZfImp (mZfMem 0 1) (mZfEx 2 (mZfAnd (mZfMem 2 1) mAxInfSingleton)))))

@[simp]
theorem mZfMem_zero_zero : mZfMem (0 : PAM M) 0 = 1 := by
  have h : mZfMem (0 : PAM M) 0 = mZfMem ((0 : ℕ) : PAM M) ((0 : ℕ) : PAM M) := rfl
  simp only [mZfMem, mPair_zero_zero]
  have h1 : mPair ((0 : ℕ) : PAM M) ((1 : ℕ) : PAM M) = (cantorPair 0 1 : PAM M) :=
    mPair_natCast 0 1
  have hc : cantorPair 0 1 = 1 := rfl
  rw [hc] at h1
  simpa using h1

private theorem pzEq_evalPAM (v : ℕ → PAM M) (x y : PairingTerm) :
    evalPairingTerm v (pzEq x y) = mZfEq (evalPairingTerm v x) (evalPairingTerm v y) := by
  simp [pzEq, mZfEq, evalPairingTerm]
private theorem pzMem_evalPAM (v : ℕ → PAM M) (x y : PairingTerm) :
    evalPairingTerm v (pzMem x y) = mZfMem (evalPairingTerm v x) (evalPairingTerm v y) := by
  simp [pzMem, mZfMem, evalPairingTerm]
private theorem pzImp_evalPAM (v : ℕ → PAM M) (φ ψ : PairingTerm) :
    evalPairingTerm v (pzImp φ ψ) = mZfImp (evalPairingTerm v φ) (evalPairingTerm v ψ) := by
  simp [pzImp, mZfImp, evalPairingTerm]
private theorem pzNot_evalPAM (v : ℕ → PAM M) (φ : PairingTerm) :
    evalPairingTerm v (pzNot φ) = mZfNot (evalPairingTerm v φ) := by
  simp [pzNot, mZfNot, evalPairingTerm]
private theorem pzAll_evalPAM (v : ℕ → PAM M) (x φ : PairingTerm) :
    evalPairingTerm v (pzAll x φ) = mZfAll (evalPairingTerm v x) (evalPairingTerm v φ) := by
  simp [pzAll, mZfAll, evalPairingTerm]
private theorem pzEx_evalPAM (v : ℕ → PAM M) (x φ : PairingTerm) :
    evalPairingTerm v (pzEx x φ) = mZfEx (evalPairingTerm v x) (evalPairingTerm v φ) := by
  simp [pzEx, mZfEx, pzNot_evalPAM, pzAll_evalPAM]
private theorem pzAnd_evalPAM (v : ℕ → PAM M) (φ ψ : PairingTerm) :
    evalPairingTerm v (pzAnd φ ψ) = mZfAnd (evalPairingTerm v φ) (evalPairingTerm v ψ) := by
  simp [pzAnd, mZfAnd, pzNot_evalPAM, pzImp_evalPAM]

private theorem pzB1_evalPAM (v : ℕ → PAM M) (φ ψ χ : PairingTerm) :
    evalPairingTerm v (pzB1 φ ψ χ) =
      mAxB1 (evalPairingTerm v φ) (evalPairingTerm v ψ) (evalPairingTerm v χ) := by
  simp only [pzB1, mAxB1, pzImp_evalPAM]
private theorem pzB2_evalPAM (v : ℕ → PAM M) (φ : PairingTerm) :
    evalPairingTerm v (pzB2 φ) = mAxB2 (evalPairingTerm v φ) := by
  simp only [pzB2, mAxB2, pzImp_evalPAM, pzNot_evalPAM]
private theorem pzB3_evalPAM (v : ℕ → PAM M) (φ ψ : PairingTerm) :
    evalPairingTerm v (pzB3 φ ψ) = mAxB3 (evalPairingTerm v φ) (evalPairingTerm v ψ) := by
  simp only [pzB3, mAxB3, pzImp_evalPAM, pzNot_evalPAM]
private theorem pzB4_evalPAM (v : ℕ → PAM M) (x φ ψ : PairingTerm) :
    evalPairingTerm v (pzB4 x φ ψ) =
      mAxB4 (evalPairingTerm v x) (evalPairingTerm v φ) (evalPairingTerm v ψ) := by
  simp only [pzB4, mAxB4, pzImp_evalPAM, pzAll_evalPAM]
private theorem pzB6a_evalPAM (v : ℕ → PAM M) (x y z : PairingTerm) :
    evalPairingTerm v (pzB6a x y z) =
      mAxB6a (evalPairingTerm v x) (evalPairingTerm v y) (evalPairingTerm v z) := by
  simp only [pzB6a, mAxB6a, pzAnd_evalPAM, pzImp_evalPAM, pzAll_evalPAM, pzEq_evalPAM,
    pzMem_evalPAM]
private theorem pzB6b_evalPAM (v : ℕ → PAM M) (x y φ : PairingTerm) :
    evalPairingTerm v (pzB6b x y φ) =
      mAxB6b (evalPairingTerm v x) (evalPairingTerm v y) (evalPairingTerm v φ) := by
  simp only [pzB6b, mAxB6b, pzImp_evalPAM, pzAll_evalPAM]
private theorem pzB6c_evalPAM (v : ℕ → PAM M) (x φ : PairingTerm) :
    evalPairingTerm v (pzB6c x φ) = mAxB6c (evalPairingTerm v x) (evalPairingTerm v φ) := by
  simp only [pzB6c, mAxB6c, pzImp_evalPAM, pzEx_evalPAM, pzAll_evalPAM]
private theorem pzB7_evalPAM (v : ℕ → PAM M) (x y : PairingTerm) :
    evalPairingTerm v (pzB7 x y) = mAxB7 (evalPairingTerm v x) (evalPairingTerm v y) := by
  simp only [pzB7, mAxB7, pzEx_evalPAM, pzEq_evalPAM]
private theorem pzB8a_evalPAM (v : ℕ → PAM M) (x y z : PairingTerm) :
    evalPairingTerm v (pzB8a x y z) =
      mAxB8a (evalPairingTerm v x) (evalPairingTerm v y) (evalPairingTerm v z) := by
  simp only [pzB8a, mAxB8a, pzImp_evalPAM, pzEq_evalPAM]
private theorem pzB8b_evalPAM (v : ℕ → PAM M) (x y z : PairingTerm) :
    evalPairingTerm v (pzB8b x y z) =
      mAxB8b (evalPairingTerm v x) (evalPairingTerm v y) (evalPairingTerm v z) := by
  simp only [pzB8b, mAxB8b, pzImp_evalPAM, pzEq_evalPAM, pzMem_evalPAM]
private theorem pzB8c_evalPAM (v : ℕ → PAM M) (x y z : PairingTerm) :
    evalPairingTerm v (pzB8c x y z) =
      mAxB8c (evalPairingTerm v x) (evalPairingTerm v y) (evalPairingTerm v z) := by
  simp only [pzB8c, mAxB8c, pzImp_evalPAM, pzEq_evalPAM, pzMem_evalPAM]
private theorem pzExt_evalPAM (v : ℕ → PAM M) : evalPairingTerm v pzExt = mAxExt := by
  simp only [pzExt, mAxExt, pzImp_evalPAM, pzAll_evalPAM, pzAnd_evalPAM, pzMem_evalPAM,
    pzEq_evalPAM, evalPairingTerm, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
private theorem pzRep_evalPAM (v : ℕ → PAM M) (φ : PairingTerm) :
    evalPairingTerm v (pzRep φ) = mAxRep (evalPairingTerm v φ) := by
  simp only [pzRep, pzRepRhs, mAxRep, mAxRepRhs, pzImp_evalPAM, pzAll_evalPAM, pzEx_evalPAM,
    pzAnd_evalPAM, pzMem_evalPAM, pzEq_evalPAM, evalPairingTerm, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
private theorem pzPow_evalPAM (v : ℕ → PAM M) : evalPairingTerm v pzPow = mAxPow := by
  simp only [pzPow, mAxPow, pzEx_evalPAM, pzAll_evalPAM, pzImp_evalPAM, pzMem_evalPAM,
    evalPairingTerm, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
private theorem pzUni_evalPAM (v : ℕ → PAM M) : evalPairingTerm v pzUni = mAxUni := by
  simp only [pzUni, mAxUni, pzEx_evalPAM, pzAll_evalPAM, pzImp_evalPAM, pzAnd_evalPAM,
    pzMem_evalPAM, evalPairingTerm, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
private theorem pzInf_evalPAM (v : ℕ → PAM M) : evalPairingTerm v pzInf = mAxInf := by
  simp only [pzInf, pzInfSingleton, mAxInf, mAxInfSingleton, pzEx_evalPAM, pzAnd_evalPAM,
    pzAll_evalPAM, pzImp_evalPAM, pzMem_evalPAM, pzEq_evalPAM, evalPairingTerm, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat]

/-- Whether `w : PAM M` is an axiom instance of `ZFProvable` inside `PAM M`. -/
def MIsZFAxiom (w : PAM M) : Prop :=
  w = mZfEq 0 0 ∨
  (∃ φ ψ χ : PAM M, w = mAxB1 φ ψ χ) ∨
  (∃ φ : PAM M, w = mAxB2 φ) ∨
  (∃ φ ψ : PAM M, w = mAxB3 φ ψ) ∨
  (∃ x φ ψ : PAM M, w = mAxB4 x φ ψ) ∨
  (∃ x y z : PAM M, x ≠ z ∧ z ≠ y ∧ w = mAxB6a x y z) ∨
  (∃ x y φ : PAM M, w = mAxB6b x y φ) ∨
  (∃ x φ : PAM M, w = mAxB6c x φ) ∨
  (∃ x y : PAM M, w = mAxB7 x y) ∨
  (∃ x y z : PAM M, w = mAxB8a x y z) ∨
  (∃ x y z : PAM M, w = mAxB8b x y z) ∨
  (∃ x y z : PAM M, w = mAxB8c x y z) ∨
  w = mAxExt ∨
  (∃ φ : PAM M, w = mAxRep φ) ∨
  w = mAxPow ∨
  w = mAxUni ∨
  w = mAxInf

/-- Validity of step `i` (formula `w`) in a $\beta$-coded `ZF` derivation `(c, d)` in `PAM M`. -/
def MIsZFStep (c d i w : PAM M) : Prop :=
  MIsZFAxiom w ∨
  (∃ φ χ j₁ j₂ : PAM M, j₁ < i ∧ j₂ < i ∧
    mBeta c d j₁ = φ ∧ mBeta c d j₂ = χ ∧ χ = mZfImp φ w) ∨
  (∃ x φ j : PAM M, j < i ∧ mBeta c d j = φ ∧ w = mZfAll x φ)

/-- Semantic `paZFInconsistent` witness in `PAM M`. -/
def MZFInconsistent (M : Type*) [PAStructure M] [PAModel M] : Prop :=
  ∃ n c d : PAM M,
    (∀ i ≤ n, MIsZFStep c d i (mBeta c d i)) ∧
    mBeta c d n = mZfMem 0 0

private theorem paIsZFStep_holdsIn_iff (v : ℕ → PAM M) :
    PAFormula.HoldsIn v paIsZFStep ↔ MIsZFStep (v 1) (v 2) (v 3) (v 4) := by
  unfold paIsZFStep MIsZFStep MIsZFAxiom
  rw [paDisjList_holdsIn_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  have eq_iff : ∀ (e : PairingTerm) (out : PATerm) (u : ℕ → PAM M),
      e.freshVar ≤ 10 → out.freshVar ≤ 10 →
      (PAFormula.HoldsIn u (e.eqFormula out 10) ↔ PATerm.evalIn u out = evalPairingTerm u e) :=
    fun e out u he ho ↦ eqFormula_holdsIn_iff e out 10 u he ho
  constructor
  · rintro (h0 | hmp | hgen | hb1 | hb2 | hb3 | hb4 | hb6a | hb6b | hb6c | hb7 |
      hb8a | hb8b | hb8c | hext | hrep | hpow | huni | hinf)
    · rw [eq_iff _ _ _ (by decide) (by decide)] at h0
      exact Or.inl (Or.inl (by simpa [pzEq_evalPAM, evalPairingTerm] using h0))
    · simp only [PAFormula.HoldsIn] at hmp
      rcases hmp with ⟨n5, n6, n8, n9, h8, h9, hb8, hb9, himp⟩
      set u := Function.update (Function.update
        (Function.update (Function.update v 5 n5) 6 n6) 8 n8) 9 n9
      rw [paLt_holdsIn_iff] at h8 h9
      rw [paBetaEq_holdsIn_iff] at hb8 hb9
      rw [eq_iff _ _ _ (by decide) (by decide)] at himp
      refine Or.inr (Or.inl ⟨n5, n6, n8, n9, ?_, ?_, ?_, ?_, ?_⟩)
      · simpa [u] using h8
      · simpa [u] using h9
      · simpa [u] using hb8
      · simpa [u] using hb9
      · simpa [u, pzImp_evalPAM, evalPairingTerm] using himp
    · simp only [PAFormula.HoldsIn] at hgen
      rcases hgen with ⟨n5, n6, n8, h8, hb8, hall⟩
      set u := Function.update (Function.update (Function.update v 5 n5) 6 n6) 8 n8
      rw [paLt_holdsIn_iff] at h8
      rw [paBetaEq_holdsIn_iff] at hb8
      rw [eq_iff _ _ _ (by decide) (by decide)] at hall
      refine Or.inr (Or.inr ⟨n5, n6, n8, ?_, ?_, ?_⟩)
      · simpa [u] using h8
      · simpa [u] using hb8
      · simpa [u, pzAll_evalPAM, evalPairingTerm] using hall
    · simp only [PAFormula.HoldsIn] at hb1
      rcases hb1 with ⟨n5, n6, n7, h⟩
      rw [eq_iff _ _ _ (by decide) (by decide)] at h
      exact Or.inl (Or.inr (Or.inl ⟨n5, n6, n7,
        by simpa [pzB1_evalPAM, evalPairingTerm] using h⟩))
    · simp only [PAFormula.HoldsIn] at hb2
      rcases hb2 with ⟨n5, h⟩
      rw [eq_iff _ _ _ (by decide) (by decide)] at h
      exact Or.inl (Or.inr (Or.inr (Or.inl ⟨n5,
        by simpa [pzB2_evalPAM, evalPairingTerm] using h⟩)))
    · simp only [PAFormula.HoldsIn] at hb3
      rcases hb3 with ⟨n5, n6, h⟩
      rw [eq_iff _ _ _ (by decide) (by decide)] at h
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨n5, n6,
        by simpa [pzB3_evalPAM, evalPairingTerm] using h⟩))))
    · simp only [PAFormula.HoldsIn] at hb4
      rcases hb4 with ⟨n5, n6, n7, h⟩
      rw [eq_iff _ _ _ (by decide) (by decide)] at h
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n5, n6, n7,
        by simpa [pzB4_evalPAM, evalPairingTerm] using h⟩)))))
    · simp only [PAFormula.HoldsIn] at hb6a
      rcases hb6a with ⟨n5, n6, n7, hne1, hne2, h⟩
      rw [eq_iff _ _ _ (by decide) (by decide)] at h
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨n5, n6, n7, by simpa using hne1, by simpa using hne2,
          by simpa [pzB6a_evalPAM, evalPairingTerm] using h⟩))))))
    · simp only [PAFormula.HoldsIn] at hb6b
      rcases hb6b with ⟨n5, n6, n7, h⟩
      rw [eq_iff _ _ _ (by decide) (by decide)] at h
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n5, n6, n7,
        by simpa [pzB6b_evalPAM, evalPairingTerm] using h⟩)))))))
    · simp only [PAFormula.HoldsIn] at hb6c
      rcases hb6c with ⟨n5, n6, h⟩
      rw [eq_iff _ _ _ (by decide) (by decide)] at h
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n5, n6,
        by simpa [pzB6c_evalPAM, evalPairingTerm] using h⟩))))))))
    · simp only [PAFormula.HoldsIn] at hb7
      rcases hb7 with ⟨n5, n6, h⟩
      rw [eq_iff _ _ _ (by decide) (by decide)] at h
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨n5, n6, by simpa [pzB7_evalPAM, evalPairingTerm] using h⟩)))))))))
    · simp only [PAFormula.HoldsIn] at hb8a
      rcases hb8a with ⟨n5, n6, n7, h⟩
      rw [eq_iff _ _ _ (by decide) (by decide)] at h
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨n5, n6, n7, by simpa [pzB8a_evalPAM, evalPairingTerm] using h⟩))))))))))
    · simp only [PAFormula.HoldsIn] at hb8b
      rcases hb8b with ⟨n5, n6, n7, h⟩
      rw [eq_iff _ _ _ (by decide) (by decide)] at h
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨n5, n6, n7,
          by simpa [pzB8b_evalPAM, evalPairingTerm] using h⟩)))))))))))
    · simp only [PAFormula.HoldsIn] at hb8c
      rcases hb8c with ⟨n5, n6, n7, h⟩
      rw [eq_iff _ _ _ (by decide) (by decide)] at h
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨n5, n6, n7,
          by simpa [pzB8c_evalPAM, evalPairingTerm] using h⟩))))))))))))
    · rw [eq_iff _ _ _ (by decide) (by decide)] at hext
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl
          (by simpa [pzExt_evalPAM] using hext))))))))))))))
    · simp only [PAFormula.HoldsIn] at hrep
      rcases hrep with ⟨n5, h⟩
      rw [eq_iff _ _ _ (by decide) (by decide)] at h
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n5,
          by simpa [pzRep_evalPAM, evalPairingTerm] using h⟩))))))))))))))
    · rw [eq_iff _ _ _ (by decide) (by decide)] at hpow
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (by simpa [pzPow_evalPAM] using hpow))))))))))))))))
    · rw [eq_iff _ _ _ (by decide) (by decide)] at huni
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (by simpa [pzUni_evalPAM] using huni)))))))))))))))))
    · rw [eq_iff _ _ _ (by decide) (by decide)] at hinf
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (by simpa [pzInf_evalPAM] using hinf)))))))))))))))))
  · rintro (hax | ⟨φ, χ, j₁, j₂, hj₁, hj₂, hb₁, hb₂, hχ⟩ | ⟨x, φ, j, hj, hbj, hall⟩)
    · rcases hax with h0 | ⟨a, b, c, h⟩ | ⟨a, h⟩ | ⟨a, b, h⟩ | ⟨a, b, c, h⟩ |
        ⟨a, b, c, hac, hcb, h⟩ | ⟨a, b, c, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ |
        ⟨a, b, c, h⟩ | ⟨a, b, c, h⟩ | ⟨a, b, c, h⟩ | hext | ⟨a, h⟩ | hpow | huni | hinf
      · refine Or.inl ?_
        rw [eq_iff _ _ _ (by decide) (by decide)]
        simpa [pzEq_evalPAM, evalPairingTerm] using h0
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c, ?_⟩)))
        rw [eq_iff _ _ _ (by decide) (by decide)]
        simpa [pzB1_evalPAM, evalPairingTerm] using h
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ?_⟩))))
        rw [eq_iff _ _ _ (by decide) (by decide)]
        simpa [pzB2_evalPAM, evalPairingTerm] using h
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, ?_⟩)))))
        rw [eq_iff _ _ _ (by decide) (by decide)]
        simpa [pzB3_evalPAM, evalPairingTerm] using h
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c, ?_⟩))))))
        rw [eq_iff _ _ _ (by decide) (by decide)]
        simpa [pzB4_evalPAM, evalPairingTerm] using h
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨a, b, c, ?_, ?_, ?_⟩)))))))
        · simpa [PAFormula.HoldsIn] using hac
        · simpa [PAFormula.HoldsIn] using hcb
        · rw [eq_iff _ _ _ (by decide) (by decide)]
          simpa [pzB6a_evalPAM, evalPairingTerm] using h
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨a, b, c, ?_⟩))))))))
        rw [eq_iff _ _ _ (by decide) (by decide)]
        simpa [pzB6b_evalPAM, evalPairingTerm] using h
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨a, b, ?_⟩)))))))))
        rw [eq_iff _ _ _ (by decide) (by decide)]
        simpa [pzB6c_evalPAM, evalPairingTerm] using h
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨a, b, ?_⟩))))))))))
        rw [eq_iff _ _ _ (by decide) (by decide)]
        simpa [pzB7_evalPAM, evalPairingTerm] using h
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c, ?_⟩)))))))))))
        rw [eq_iff _ _ _ (by decide) (by decide)]
        simpa [pzB8a_evalPAM, evalPairingTerm] using h
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c, ?_⟩))))))))))))
        rw [eq_iff _ _ _ (by decide) (by decide)]
        simpa [pzB8b_evalPAM, evalPairingTerm] using h
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c, ?_⟩)))))))))))))
        rw [eq_iff _ _ _ (by decide) (by decide)]
        simpa [pzB8c_evalPAM, evalPairingTerm] using h
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))))
        rw [eq_iff _ _ _ (by decide) (by decide)]
        simpa [pzExt_evalPAM] using hext
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ?_⟩)))))))))))))))
        rw [eq_iff _ _ _ (by decide) (by decide)]
        simpa [pzRep_evalPAM, evalPairingTerm] using h
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ?_))))))))))))))))
        rw [eq_iff _ _ _ (by decide) (by decide)]
        simpa [pzPow_evalPAM] using hpow
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ?_)))))))))))))))))
        rw [eq_iff _ _ _ (by decide) (by decide)]
        simpa [pzUni_evalPAM] using huni
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr ?_)))))))))))))))))
        rw [eq_iff _ _ _ (by decide) (by decide)]
        simpa [pzInf_evalPAM] using hinf
    · refine Or.inr (Or.inl ⟨φ, χ, j₁, j₂, ?_, ?_, ?_, ?_, ?_⟩)
      · rw [paLt_holdsIn_iff]; simpa using hj₁
      · rw [paLt_holdsIn_iff]; simpa using hj₂
      · rw [paBetaEq_holdsIn_iff]; simpa using hb₁
      · rw [paBetaEq_holdsIn_iff]; simpa using hb₂
      · rw [eq_iff _ _ _ (by decide) (by decide)]
        simpa [pzImp_evalPAM, evalPairingTerm] using hχ
    · refine Or.inr (Or.inr (Or.inl ⟨x, φ, j, ?_, ?_, ?_⟩))
      · rw [paLt_holdsIn_iff]; simpa using hj
      · rw [paBetaEq_holdsIn_iff]; simpa using hbj
      · rw [eq_iff _ _ _ (by decide) (by decide)]
        simpa [pzAll_evalPAM, evalPairingTerm] using hall

theorem paDef_mIsZFStep {k : ℕ} {fc fd fi fw : (Fin k → PAM M) → PAM M}
    (hc : PAFunN k fc) (hd : PAFunN k fd) (hi : PAFunN k fi) (hw : PAFunN k fw) :
    PADefN k (fun a ↦ MIsZFStep (fc a) (fd a) (fi a) (fw a)) := by
  have hbase : PADefN (k + 4) (fun b : Fin (k + 4) → PAM M ↦
      MIsZFStep (b ⟨k, by omega⟩) (b ⟨k + 1, by omega⟩)
        (b ⟨k + 2, by omega⟩) (b (Fin.last (k + 3)))) := by
    let σ : ℕ → ℕ := fun z ↦
      if z = 1 then k
      else if z = 2 then k + 1
      else if z = 3 then k + 2
      else if z = 4 then k + 3
      else z + k + 4
    have hσ_inj : Function.Injective σ := by
      intro x y hxy
      dsimp only [σ] at hxy
      split_ifs at hxy <;> omega
    refine ⟨PAFormula.rename σ paIsZFStep, fun _ ↦ 0, fun b ↦ ?_⟩
    rw [PAFormula.holdsIn_rename hσ_inj, paIsZFStep_holdsIn_iff]
    have h1 : (paEnv (fun _ ↦ (0 : PAM M)) b ∘ σ) 1 = b ⟨k, by omega⟩ :=
      paEnv_lt _ _ (by omega : k < k + 4)
    have h2 : (paEnv (fun _ ↦ (0 : PAM M)) b ∘ σ) 2 = b ⟨k + 1, by omega⟩ :=
      paEnv_lt _ _ (by omega : k + 1 < k + 4)
    have h3 : (paEnv (fun _ ↦ (0 : PAM M)) b ∘ σ) 3 = b ⟨k + 2, by omega⟩ :=
      paEnv_lt _ _ (by omega : k + 2 < k + 4)
    have h4 : (paEnv (fun _ ↦ (0 : PAM M)) b ∘ σ) 4 = b (Fin.last (k + 3)) :=
      paEnv_lt _ _ (Nat.lt_succ_self (k + 3))
    rw [h1, h2, h3, h4]
  have s1 := paDef_subst_last (paFun_weaken (paFun_weaken (paFun_weaken hw))) hbase
  have s2 := paDef_subst_last (paFun_weaken (paFun_weaken hi)) s1
  have s3 := paDef_subst_last (paFun_weaken hd) s2
  have s4 := paDef_subst_last hc s3
  refine paDefN_congr (fun a ↦ ?_) s4
  simp only [Fin.snoc_last, Fin.init_snoc]
  rw [fin_snoc_lt _ _ (by omega) (by omega),
    fin_snoc_lt _ _ (by omega) (by omega),
    fin_snoc_lt _ _ (by omega) (by omega),
    fin_snoc_eq,
    fin_snoc_lt _ _ (by omega) (by omega),
    fin_snoc_lt _ _ (by omega) (by omega),
    fin_snoc_eq,
    fin_snoc_lt _ _ (by omega) (by omega),
    fin_snoc_eq]

theorem paZFInconsistent_holdsIn_iff (v : ℕ → PAM M) :
    PAFormula.HoldsIn v paZFInconsistent ↔ MZFInconsistent M := by
  unfold paZFInconsistent MZFInconsistent
  simp only [PAFormula.HoldsIn]
  constructor
  · rintro ⟨n, c, d, hsteps, hfinal⟩
    set v2 := Function.update (Function.update (Function.update v 0 n) 1 c) 2 d
    rcases hfinal with ⟨w, hbw, hmem⟩
    set v4 := Function.update v2 4 w
    have hw_eq : mBeta c d n = w := by
      have := (paBetaEq_holdsIn_iff v4 (.var 1) (.var 2) (.var 0) (.var 4)).mp hbw
      simpa [v4, v2] using this
    have hw_mem : w = mZfMem 0 0 := by
      have := (eqFormula_holdsIn_iff (pzMem (.const 0) (.const 0)) (.var 4) 10 v4
        (by decide) (by decide)).mp hmem
      simpa [v4, pzMem_evalPAM, evalPairingTerm] using this
    refine ⟨n, c, d, ?_, hw_eq.trans hw_mem⟩
    intro i hle
    have hle' : PAFormula.HoldsIn (Function.update v2 3 i) (paLe (.var 3) (.var 0)) := by
      rw [paLe_holdsIn_iff]
      simpa [v2] using hle
    obtain ⟨wi, hbwi, hst⟩ := hsteps i hle'
    set u4 := Function.update (Function.update v2 3 i) 4 wi
    have hwi_eq : mBeta c d i = wi := by
      have := (paBetaEq_holdsIn_iff u4 (.var 1) (.var 2) (.var 3) (.var 4)).mp hbwi
      simpa [u4, v2] using this
    have hst' := (paIsZFStep_holdsIn_iff u4).mp hst
    simp only [u4, v2, Function.update_self,
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 4),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 4),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 4),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 3)] at hst'
    rwa [hwi_eq]
  · rintro ⟨n, c, d, hsteps, hfinal⟩
    refine ⟨n, c, d, ?_⟩
    set v2 := Function.update (Function.update (Function.update v 0 n) 1 c) 2 d
    refine ⟨?_, ?_⟩
    · intro i hle
      rw [paLe_holdsIn_iff] at hle
      have hi_le : i ≤ n := by simpa [v2] using hle
      refine ⟨mBeta c d i, ?_⟩
      set u4 := Function.update (Function.update v2 3 i) 4 (mBeta c d i)
      refine ⟨?_, ?_⟩
      · rw [paBetaEq_holdsIn_iff]
        simp [u4, v2]
      · rw [paIsZFStep_holdsIn_iff]
        simpa [u4, v2] using hsteps i hi_le
    · refine ⟨mZfMem 0 0, ?_⟩
      set v4 := Function.update v2 4 (mZfMem 0 0)
      refine ⟨?_, ?_⟩
      · rw [paBetaEq_holdsIn_iff]
        simpa [v4, v2] using hfinal
      · rw [eqFormula_holdsIn_iff _ (.var 4) 10 v4 (by decide) (by decide)]
        simp [v4, pzMem_evalPAM, evalPairingTerm]

end ZFInternal

end OpenTuring.Theory.ZF.ORear.Internal
