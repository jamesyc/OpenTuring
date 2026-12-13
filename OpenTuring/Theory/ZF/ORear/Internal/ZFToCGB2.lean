/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Theory.ZF.ORear.Internal.InternalReplacement

/-! Lift the remaining set axioms and transport an internal ZF refutation to CGB2. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal

open OpenTuring.Calculus.ORear
open OpenTuring.ClassicalProof.Arithmetic.Translation
open OpenTuring.ClassicalProof.Named
open OpenTuring.Theory.ZF.ORear
open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.Theory.ZF.ORear.Internal.Hull
open OpenTuring.Arithmetic.Model

section MainLink4a

variable {M : Type} [PAStructure M] [PAModel M]

private theorem foFormulaToA_interp_bisim :
    ∀ φ : FOFormula,
      (foFormulaToA (φ.interp foBisim foMemQ) : PAM M) =
        (foBisimInterp M).interpA (foFormulaToA φ)
  | .bot => by simp [FOFormula.interp, foFormulaToA]
  | .eq x y => by
    simp [FOFormula.interp, foFormulaToA, foFormulaToA_foBisim, foBisimInterp]
  | .mem x y => by
    simp [FOFormula.interp, foFormulaToA, foFormulaToA_foMemQ, foBisimInterp]
  | .imp φ₁ φ₂ => by
    simp [FOFormula.interp, foFormulaToA, (foBisimInterp M).interpA_imp,
      foFormulaToA_interp_bisim φ₁, foFormulaToA_interp_bisim φ₂]
  | .all x φ₁ => by
    simp [FOFormula.interp, foFormulaToA, (foBisimInterp M).interpA_all,
      foFormulaToA_interp_bisim φ₁]

private theorem nd_extA :
    NDProvA (CGB2AxNoPredA (M := M)) 0 ((foBisimInterp M).interpA (foAxExtA M)) := by
  have d := nd_cgb2_to_ndProvA (M := M) (nd_ext (bisimKit SOps.sOpsKit))
  rw [foFormulaToA_interp_bisim] at d
  have heq : (foFormulaToA (decodeZF OpenTuring.Calculus.ORear.axExt) : PAM M) = foAxExtA M := by
    simp [OpenTuring.Calculus.ORear.axExt, foAxExtA, foFormulaToA, fAndA, fNegA]
  rwa [heq] at d

private theorem nd_powA :
    NDProvA (CGB2AxNoPredA (M := M)) 0 ((foBisimInterp M).interpA (foAxPowA M)) := by
  have d := nd_cgb2_to_ndProvA (M := M) (nd_pow SOps.sOpsKit (bisimKit SOps.sOpsKit))
  rw [foFormulaToA_interp_bisim] at d
  have heq : (foFormulaToA (decodeZF OpenTuring.Calculus.ORear.axPow) : PAM M) = foAxPowA M := by
    simp [OpenTuring.Calculus.ORear.axPow, foAxPowA, foFormulaToA, fExA, fNegA]
  rwa [heq] at d

private theorem nd_uniA :
    NDProvA (CGB2AxNoPredA (M := M)) 0 ((foBisimInterp M).interpA (foAxUniA M)) := by
  have d := nd_cgb2_to_ndProvA (M := M) (nd_uni SOps.sOpsKit (bisimKit SOps.sOpsKit))
  rw [foFormulaToA_interp_bisim] at d
  have heq : (foFormulaToA (decodeZF OpenTuring.Calculus.ORear.axUni) : PAM M) = foAxUniA M := by
    simp [OpenTuring.Calculus.ORear.axUni, foAxUniA, foFormulaToA, fExA, fAndA, fNegA]
  rwa [heq] at d

private theorem nd_infA :
    NDProvA (CGB2AxNoPredA (M := M)) 0 ((foBisimInterp M).interpA (foAxInfA M)) := by
  have d := nd_cgb2_to_ndProvA (M := M) (nd_inf SOps.sOpsKit (bisimKit SOps.sOpsKit))
  rw [foFormulaToA_interp_bisim] at d
  have heq : (foFormulaToA (decodeZF OpenTuring.Calculus.ORear.axInf) : PAM M) = foAxInfA M := by
    simp [OpenTuring.Calculus.ORear.axInf, OpenTuring.Calculus.ORear.axInfSingleton, foAxInfA,
      foAxInfSingletonA, foFormulaToA, fExA, fAndA, fNegA]
  rwa [heq] at d

/-- `NDProvA` form: internal `ZF` inconsistency implies internal `C_NEQ + G_B2` refutation. -/
theorem mzfInconsistent_to_ndProvA_cgb2 (h : MZFInconsistent M) :
    NDProvA (CGB2AxA (M := M)) 0 (fBotA M) := by
  rcases h with ⟨n, c, d, ht, hlast⟩
  have hM : NDProvA (CGB2AxNoPredA (M := M)) 0
      ((foBisimInterp M).interpA (decodeZFA (mBeta c d n))) :=
    mzfProvable_interp_to_ndProvA paDef_cgb2AxNoPredA (foBisimInterp M)
      (fun v a b hva hvb ↦ by simp [foBisimInterp, hasFreeA_foBisimA, bOrA, bEqA, hva, hvb])
      (fun v a b hva hvb ↦ by simp [foBisimInterp, hasFreeA_foMemQA, bOrA, bEqA, hva, hvb])
      foBisimA_refl foBisimA_b7 foBisimA_trans foMemQA_congrL foMemQA_congrR
      nd_extA nd_repA nd_powA nd_uniA nd_infA ht n (le_refl n)
  rw [hlast, decodeZFA_mZfMem, (foBisimInterp M).interpA_mem] at hM
  have hall : NDProvA (CGB2AxNoPredA (M := M)) 0 (fAllA 0 (foMemQA 0 0)) :=
    ndProvA_allI (ctxFreshA_zero 0) hM
  have href_pure : ND CGB2Ax [] (.imp (.all 0 (foMemQ 0 0)) .bot) := by
    let kB := bisimKit SOps.sOpsKit
    refine ND.impI ?_
    refine ND.exE_free (fun χ hχ ↦ by
      cases hχ with
      | head => simp [FOFormula.hasFree, kB.hasFree_memQ, natEq]
      | tail _ ht => cases ht) rfl (nd_empty_ex (Γ := [.all 0 (foMemQ 0 0)]) 1) ?_
    have h11 : ND CGB2Ax [foEmpty 1, .all 0 (foMemQ 0 0)] (foMemQ 1 1) :=
      ND.allE_via_eq (x := 0) (y := 1) (.impI (kB.memQ_congr _ 0 1 0 1 ND.hyp0 ND.hyp0))
        (by rw [kB.hasFree_memQ]; simp [natEq]) ND.hyp1
    refine kB.memQ_elim _ 1 1 2 _
      (by simp [FOFormula.hasFree, hasFree_foEmpty, kB.hasFree_memQ, natEq])
      rfl (by decide) (by decide) h11 ?_
    refine foMemS_elim (w := 3)
      (by simp [FOFormula.hasFree, hasFree_foMemS, hasFree_foEmpty,
            kB.hasFree_bisim, kB.hasFree_memQ, natEq])
      rfl (by decide) (by decide) (ND.andEL ND.hyp0) ?_
    exact foEmpty_elim ND.hyp2 (ND.andER ND.hyp0)
  have href : NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (fAllA 0 (foMemQA 0 0)) (fBotA M)) := by
    have hd := nd_cgb2_to_ndProvA (M := M) href_pure
    simpa only [ctxToA, foFormulaToA, foFormulaToA_foMemQ, Nat.cast_zero] using hd
  have hbot : NDProvA (CGB2AxNoPredA (M := M)) 0 (fBotA M) := ndProvA_impE href hall
  exact ndProvA_mapAx paDef_cgb2AxNoPredA paDef_cgb2AxA
    (fun _ hax ↦ ndProvA_ax 0 (cgb2AxNoPredA_to_cgb2AxA hax)) hbot

/-- Headline theorem: internal `ZF` inconsistency implies `CInconsistentA (PAM M)`. -/
theorem mzfInconsistent_to_cInconsistentA (h : MZFInconsistent M) :
    OpenTuring.Arithmetic.Model.CInconsistentA (PAM M) :=
  ndProvA_cgb2_refutation (mzfInconsistent_to_ndProvA_cgb2 h)

end MainLink4a

end OpenTuring.Theory.ZF.ORear.Internal
