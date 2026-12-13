/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Completeness

@[expose] public section
namespace OpenTuring.Calculus.CGB2.BeforeAX.Internal

open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_cQSw_ne_cISw (x a u v : A) : cQSwA A x a ≠ cISwA A u v := by
  intro heq
  unfold cQSwA cISwA at heq
  have hmod := congrArg (fun t => modA A t (ofNatA A 4)) heq
  have hL : modA A (addA A (mulA A (ofNatA A 4) (pairC A x a)) (ofNatA A 5)) (ofNatA A 4) =
      ofNatA A 1 := by
    have h5 : ofNatA A 5 = addA A (ofNatA A 4) (ofNatA A 1) := (pa_ofNat_add hPA 4 1).symm
    rw [h5, ← pa_add_assoc hPA, ← (basicLaws_of_model hPA).mul_succ, pa_add_comm hPA, pa_mul_comm hPA (ofNatA A 4),
      pa_mod_add_mul_right hPA]
    exact pa_mod_eq_of_lt hPA ((pa_ofNat_lt_iff hPA).mpr (by decide : 1 < 4))
  have hR : modA A (addA A (mulA A (ofNatA A 4) (pairC A v u)) (ofNatA A 4)) (ofNatA A 4) =
    zeroA A := by
    rw [← (basicLaws_of_model hPA).mul_succ, ← pa_zero_add hPA (mulA A (ofNatA A 4) _),
      pa_mul_comm hPA (ofNatA A 4), pa_mod_add_mul_right hPA, ← pa_ofNat_zero]
    exact pa_mod_eq_of_lt hPA ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 4))
  rw [hL, hR] at hmod
  exact absurd (pa_ofNat_inj hPA (hmod.trans (pa_ofNat_zero (A := A)).symm)) (by decide)

/-- In the absence of extra axioms, the quantifier tag at the end of AX
already fails the implication test. Five shifts save the original top. -/
noncomputable def Reset.empty : Reset (A := A) ⟨[]⟩ where
  push tail := consCommand (arithmeticOperations A) (.ax (zeroA A) (ofNatA A 1) (zeroA A))
    (shiftWord (arithmeticOperations A) 5 (consCommand (arithmeticOperations A) (.mp (zeroA A)) tail))
  runs := by
    classical
    intro t w d h tail finish rest
    apply tail_ax hPA (zero_ne_add_one hPA d)
    simp only [List.append_nil, List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil]
    iterate 5 apply outcome_shift hPA
    apply outcome_mp_ne hPA (pa_cQSw_ne_cISw hPA _ _ _ _)
    simpa only [(basicLaws_of_model hPA).add_zero] using rest

end OpenTuring.Calculus.CGB2.BeforeAX.Internal
