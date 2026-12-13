/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.ClassicalProof.Arithmetic.Internal.Deduction

/-! The internal axiom predicate for O'Rear's presentation of ZF. -/

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM

variable {M : Type*} [PAStructure M] [PAModel M]

/-- Internal `foAxExt` (Extensionality). -/
noncomputable def foAxExtA (M : Type*) [PAStructure M] [PAModel M] : PAM M :=
  fImpA (fAllA 2 (fAndA (fImpA (fMemA 2 0) (fMemA 2 1)) (fImpA (fMemA 2 1) (fMemA 2 0))))
    (fEqA 0 1)

/-- Internal `foAxRepRhs φ`. -/
noncomputable def foAxRepRhsA (φ : PAM M) : PAM M :=
  fExA 3 (fAndA (fMemA 3 0) (fAllA 1 φ))

/-- Internal `foAxRep φ` (Replacement schema instance). -/
noncomputable def foAxRepA (φ : PAM M) : PAM M :=
  fImpA
    (fAllA 3 (fExA 1 (fAllA 2 (fImpA (fAllA 1 φ) (fEqA 2 1)))))
    (fExA 1 (fAllA 2 (fAndA (fImpA (fMemA 2 1) (foAxRepRhsA φ))
      (fImpA (foAxRepRhsA φ) (fMemA 2 1)))))

theorem paFun_foAxRepRhsA {k : ℕ} {fφ : (Fin k → PAM M) → PAM M} (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ foAxRepRhsA (fφ xs)) :=
  paFun_fExA (paFun_const 3)
    (paFun_fAndA (paFun_fMemA (paFun_const 3) (paFun_const 0)) (paFun_fAllA (paFun_const 1) hφ))

theorem paFun_foAxRepA {k : ℕ} {fφ : (Fin k → PAM M) → PAM M} (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ foAxRepA (fφ xs)) :=
  paFun_fImpA
    (paFun_fAllA (paFun_const 3) (paFun_fExA (paFun_const 1) (paFun_fAllA (paFun_const 2)
      (paFun_fImpA (paFun_fAllA (paFun_const 1) hφ) (paFun_fEqA (paFun_const 2) (paFun_const 1))))))
    (paFun_fExA (paFun_const 1) (paFun_fAllA (paFun_const 2)
      (paFun_fAndA (paFun_fImpA (paFun_fMemA (paFun_const 2) (paFun_const 1))
        (paFun_foAxRepRhsA hφ))
        (paFun_fImpA (paFun_foAxRepRhsA hφ) (paFun_fMemA (paFun_const 2) (paFun_const 1))))))

/-- Internal `foAxPow` (Power Set). -/
noncomputable def foAxPowA (M : Type*) [PAStructure M] [PAModel M] : PAM M :=
  fExA 1 (fAllA 2 (fImpA (fAllA 3 (fImpA (fMemA 3 2) (fMemA 3 0))) (fMemA 2 1)))

/-- Internal `foAxUni` (Union). -/
noncomputable def foAxUniA (M : Type*) [PAStructure M] [PAModel M] : PAM M :=
  fExA 1 (fAllA 2 (fImpA (fExA 3 (fAndA (fMemA 2 3) (fMemA 3 0))) (fMemA 2 1)))

/-- Internal singleton helper for `foAxInf`. -/
noncomputable def foAxInfSingletonA (M : Type*) [PAStructure M] [PAModel M] : PAM M :=
  fAllA 1 (fAndA (fImpA (fMemA 1 2) (fEqA 1 0)) (fImpA (fEqA 1 0) (fMemA 1 2)))

/-- Internal `foAxInf` (Infinity). -/
noncomputable def foAxInfA (M : Type*) [PAStructure M] [PAModel M] : PAM M :=
  fExA 1 (fAndA (fMemA 0 1)
    (fAllA 0 (fImpA (fMemA 0 1) (fExA 2 (fAndA (fMemA 2 1) (foAxInfSingletonA M))))))

/-- Internal ZF axioms (`Ext, Rep, Pow, Uni, Inf`, in the five-axiom presentation). -/
def ZFAxA (A : PAM M) : Prop :=
  A = foAxExtA M ∨
  (∃ φ : PAM M, A = foAxRepA φ) ∨
  A = foAxPowA M ∨
  A = foAxUniA M ∨
  A = foAxInfA M

theorem paDef_zfAxA : PADef1 (fun A : PAM M ↦ ZFAxA A) :=
  paDef_or (paDef_eq (paFun_proj 0) (paFun_const (foAxExtA M)))
    (paDef_or (paDef_ex (paDef_eq (paFun_proj 0) (paFun_foAxRepA (paFun_proj (Fin.last 1)))))
      (paDef_or (paDef_eq (paFun_proj 0) (paFun_const (foAxPowA M)))
        (paDef_or (paDef_eq (paFun_proj 0) (paFun_const (foAxUniA M)))
          (paDef_eq (paFun_proj 0) (paFun_const (foAxInfA M))))))

end OpenTuring.Theory.ZF.ORear.Internal
