/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Internal.FormulaStep

/-! Some recursive predicates combine several atomic tags into one branch.
Keep those relations definitionally available to clients, while deriving all
trace obligations from the six-tag algebra. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.PAM

variable {M : Type*} [PAStructure M] [PAModel M]

theorem fTagA_le_three_iff (c : PAM M) :
    fTagA c ≤ 3 ↔ fTagA c = 0 ∨ fTagA c = 1 ∨ fTagA c = 2 ∨ fTagA c = 3 := by
  constructor
  · intro h
    rcases tag_cases_six (fTagA_lt_six c) with h0 | h1 | h2 | h3 | h4 | h5
    · exact .inl h0
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h2))
    · exact .inr (.inr (.inr h3))
    · exact (pam_le3_ne4 h h4).elim
    · exact (pam_le3_ne5 h h5).elim
  · rintro (h | h | h | h) <;> rw [h]
    · exact zero_le_pam 3
    · exact pam_1_le_3
    · exact pam_2_le_3

namespace FormulaAlgebra
variable (S : FormulaAlgebra M)
variable (R : (PAM M → PAM M → PAM M → Prop) → PAM M → PAM M → PAM M → Prop)

/-- Present the same recursion with grouped leaves. The equality must hold
for *every* child lookup, not just for the total function after evaluation. -/
noncomputable def toSpecAs (h : R = S.step) : TreeRecSpec M where
  Step := R
  mono := by rw [h]; exact S.toSpec.mono
  det := by rw [h]; exact S.toSpec.det
  def3 := by rw [h]; exact S.toSpec.def3
  step_ex := by rw [h]; exact S.toSpec.step_ex

theorem toSpecAs_eq (h : R = S.step) : S.toSpecAs R h = S.toSpec := by
  subst R
  rfl

end FormulaAlgebra
end OpenTuring.ClassicalProof.Arithmetic.Internal
