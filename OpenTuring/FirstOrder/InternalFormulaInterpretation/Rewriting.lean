module
public import OpenTuring.FirstOrder.InternalFormulaInterpretation.Formulas
public import OpenTuring.FirstOrder.RelationalCodeInclusion.Rewriting

/-! Internal free-parameter shifting and bound substitution commute with
relation-template interpretation. The induction is over the actual formula
codes in the arithmetic model, including its nonstandard codes. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalFormulaInterpretation

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {S T : Language} [S.Encodable] [S.LORDefinable] [T.Encodable] [T.LORDefinable]
variable [RelationalLanguage S V]

namespace Templates
variable (templates : Templates S T V)

theorem formula_shift {p : V} : IsUFormula S p →
    templates.formula (shift S p) = shift T (templates.formula p) := by
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · definability
  · intro k r v hr hv
    rw [shift_rel hr hv,templates.formula_rel hr hv.termShiftVec,
      templates.formula_rel hr hv,templates.atom_shift hr hv]
  · intro k r v hr hv
    rw [shift_nrel hr hv,templates.formula_nrel hr hv.termShiftVec,
      templates.formula_nrel hr hv,templates.atom_shift hr hv,
      shift_neg (templates.atom_formed hr hv.isSemitermVec)]
  · simp
  · simp
  · intro p q hp hq ihp ihq
    rw [shift_and hp hq,templates.formula_and hp.shift hq.shift,
      templates.formula_and hp hq,
      shift_and (templates.formula_isUFormula hp) (templates.formula_isUFormula hq),ihp,ihq]
  · intro p q hp hq ihp ihq
    rw [shift_or hp hq,templates.formula_or hp.shift hq.shift,
      templates.formula_or hp hq,
      shift_or (templates.formula_isUFormula hp) (templates.formula_isUFormula hq),ihp,ihq]
  · intro p hp ih
    rw [shift_all hp,templates.formula_all hp.shift,templates.formula_all hp,
      shift_all (templates.formula_isUFormula hp),ih]
  · intro p hp ih
    rw [shift_exs hp,templates.formula_exs hp.shift,templates.formula_exs hp,
      shift_exs (templates.formula_isUFormula hp),ih]

theorem formula_subst {scope p target values : V} (formed : IsSemiformula S scope p)
    (replacement : IsSemitermVec S scope target values) :
    templates.formula (subst S values p) = subst T values (templates.formula p) := by
  have general : ∀ {scope p : V}, IsSemiformula S scope p →
      ∀ target values, IsSemitermVec S scope target values →
        templates.formula (subst S values p) = subst T values (templates.formula p) := by
    apply IsSemiformula.pi1_structural_induction
      (P := fun scope p => ∀ target values, IsSemitermVec S scope target values →
        templates.formula (subst S values p) = subst T values (templates.formula p))
      (by definability)
    · intro scope k r v hr hv target values hw
      rw [substs_rel hr hv.isUTerm,templates.formula_rel hr (hw.termSubstVec hv).isUTerm,
        templates.formula_rel hr hv.isUTerm,templates.atom_subst hr hv hw]
    · intro scope k r v hr hv target values hw
      rw [substs_nrel hr hv.isUTerm,templates.formula_nrel hr (hw.termSubstVec hv).isUTerm,
        templates.formula_nrel hr hv.isUTerm,templates.atom_subst hr hv hw,
        substs_neg (templates.atom_formed hr hv) (RelationalCodeInclusion.termVec hw)]
    · intro scope target values _; simp
    · intro scope target values _; simp
    · intro scope p q hp hq ihp ihq target values hw
      rw [substs_and hp.isUFormula hq.isUFormula,
        templates.formula_and (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
        templates.formula_and hp.isUFormula hq.isUFormula,
        substs_and (templates.formula_isUFormula hp.isUFormula)
          (templates.formula_isUFormula hq.isUFormula),ihp target values hw,ihq target values hw]
    · intro scope p q hp hq ihp ihq target values hw
      rw [substs_or hp.isUFormula hq.isUFormula,
        templates.formula_or (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
        templates.formula_or hp.isUFormula hq.isUFormula,
        substs_or (templates.formula_isUFormula hp.isUFormula)
          (templates.formula_isUFormula hq.isUFormula),ihp target values hw,ihq target values hw]
    · intro scope p hp ih target values hw
      rw [substs_all hp.isUFormula,templates.formula_all (hp.subst hw.qVec).isUFormula,
        templates.formula_all hp.isUFormula,substs_all (templates.formula_isUFormula hp.isUFormula),
        ←RelationalCodeInclusion.qVec_eq (T := T) hw.isUTerm,ih (target+1) (qVec S values) hw.qVec]
    · intro scope p hp ih target values hw
      rw [substs_ex hp.isUFormula,templates.formula_exs (hp.subst hw.qVec).isUFormula,
        templates.formula_exs hp.isUFormula,substs_ex (templates.formula_isUFormula hp.isUFormula),
        ←RelationalCodeInclusion.qVec_eq (T := T) hw.isUTerm,ih (target+1) (qVec S values) hw.qVec]
  exact general formed target values replacement

theorem formula_substs1 {scope p term : V} (formed : IsSemiformula S 1 p)
    (argument : IsSemiterm S scope term) :
    templates.formula (substs1 S term p) = substs1 T term (templates.formula p) := by
  exact templates.formula_subst formed (by simpa using argument : IsSemitermVec S 1 scope (?[term] : V))

theorem formula_free {p : V} (formed : IsSemiformula S 1 p) :
    templates.formula (free S p) = free T (templates.formula p) := by
  unfold free
  rw [templates.formula_substs1 formed.shift (by simp : IsSemiterm S 0 (^&0 : V)),
    templates.formula_shift formed.isUFormula]

end Templates
end OpenTuring.FirstOrder.InternalFormulaInterpretation
