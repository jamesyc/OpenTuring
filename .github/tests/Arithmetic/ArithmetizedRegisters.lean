module
import OpenTuring.ClassicalProof.Arithmetic.Internal.ModelBridge
import OpenTuring.RegisterMachine.Basic

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.ORear.Internal.Refutation

open FirstOrder OpenTuring.ClassicalProof.Arithmetic OpenTuring.Arithmetic.Model

example (r : Fin 2) (z n : Fin 3) :
    (.decNZ r z n : OpenTuring.RegisterMachine.Instruction (Fin 2) (Fin 3)) = OpenTuring.RegisterMachine.Instruction.decNZ r z n := rfl

example (program : OpenTuring.RegisterMachine.Program (Fin 2) (Fin 3)) : OpenTuring.RegisterMachine.Program (Fin 2) (Fin 3) := program

example {M : Type} [PAStructure M] [PAModel M] : PAM M ⊨ PA :=
  OpenTuring.ClassicalProof.Arithmetic.Internal.pam_models_PA

-- Both sequence interfaces use the same internal indices, including a
-- zero-length prefix; neither length is required to be a numeral.
open OpenTuring.ClassicalProof.Arithmetic.PAM
example {M : Type u} [PAStructure M] [PAModel M] (n m a b c d : PAM M) :
    ∃ x y, (∀ i < n, mBeta x y i = mBeta a b i) ∧
      (∀ j < m, mBeta x y (n + j) = mBeta c d j) :=
  mBeta_concat n a b m c d

example {M : Type u} [PAStructure M] [PAModel M] (x : PAM M) :
    x / 0 = 0 ∧ x % 0 = x := by
  open OpenTuring.ClassicalProof.Arithmetic.Internal in
  rw [← divA_pam_eq x 0, ← modA_pam_eq x 0]
  exact ⟨pa_div_zero OpenTuring.ClassicalProof.Arithmetic.Internal.pam_models_PA x,
    pa_mod_zero OpenTuring.ClassicalProof.Arithmetic.Internal.pam_models_PA x⟩

example {M : Type u} [PAStructure M] [PAModel M] (x y : PAM M) :
    pairC (PAM M) x y = mPair y x ∧ cUnpairA (PAM M) (mPair x y) = (x, y) := by
  open OpenTuring.ClassicalProof.Arithmetic.Internal in
  exact ⟨pairC_pam_eq x y, (cUnpairA_pam_eq _).trans (mUnpair_mPair _ _)⟩
