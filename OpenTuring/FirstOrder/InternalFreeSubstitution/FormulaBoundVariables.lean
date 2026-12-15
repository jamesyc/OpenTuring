module
public import OpenTuring.FirstOrder.InternalFreeSubstitution.FormulaLaws
public import OpenTuring.FirstOrder.InternalFreeSubstitution.BoundVariables

/-! Compatibility of free-parameter transport with quantifier instantiation. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalFreeSubstitution
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem formula_bound_subst {values n p : V}
    (environment : IsTermVec L (len values) values) (offset : V)
    (formed : IsSemiformula L n p) {m replacement : V}
    (substitution : IsSemitermVec L n m replacement) :
    formula L values offset (subst L replacement p) =
      subst L (terms L n values offset replacement) (formula L values offset p) := by
  revert m replacement
  apply IsSemiformula.pi1_structural_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ formed
  · definability
  · intro n k R ts symbol args m replacement substitution
    rw [substs_rel symbol args.isUTerm,
      formula_rel _ _ symbol (substitution.termSubstVec args).isUTerm,
      formula_rel _ _ symbol args.isUTerm,
      substs_rel symbol (terms_valid environment offset args).isUTerm,
      terms_bound_subst environment offset substitution args]
  · intro n k R ts symbol args m replacement substitution
    rw [substs_nrel symbol args.isUTerm,
      formula_nrel _ _ symbol (substitution.termSubstVec args).isUTerm,
      formula_nrel _ _ symbol args.isUTerm,
      substs_nrel symbol (terms_valid environment offset args).isUTerm,
      terms_bound_subst environment offset substitution args]
  · intros; simp
  · intros; simp
  · intro n p q hp hq ihp ihq m replacement substitution
    rw [substs_and hp.isUFormula hq.isUFormula,
      formula_and _ _ (hp.subst substitution).isUFormula (hq.subst substitution).isUFormula,
      formula_and _ _ hp.isUFormula hq.isUFormula,
      substs_and (formula_valid environment offset hp).isUFormula
        (formula_valid environment offset hq).isUFormula,ihp substitution,ihq substitution]
  · intro n p q hp hq ihp ihq m replacement substitution
    rw [substs_or hp.isUFormula hq.isUFormula,
      formula_or _ _ (hp.subst substitution).isUFormula (hq.subst substitution).isUFormula,
      formula_or _ _ hp.isUFormula hq.isUFormula,
      substs_or (formula_valid environment offset hp).isUFormula
        (formula_valid environment offset hq).isUFormula,ihp substitution,ihq substitution]
  · intro n p hp ih m replacement substitution
    rw [substs_all hp.isUFormula,formula_all _ _ (hp.subst substitution.qVec).isUFormula,
      formula_all _ _ hp.isUFormula,substs_all (formula_valid environment offset hp).isUFormula,
      ih substitution.qVec,terms_qVec environment offset substitution]
  · intro n p hp ih m replacement substitution
    rw [substs_ex hp.isUFormula,formula_exs _ _ (hp.subst substitution.qVec).isUFormula,
      formula_exs _ _ hp.isUFormula,substs_ex (formula_valid environment offset hp).isUFormula,
      ih substitution.qVec,terms_qVec environment offset substitution]

theorem formula_substs1 {values n p t : V}
    (environment : IsTermVec L (len values) values) (offset : V)
    (formed : IsSemiformula L 1 p) (witness : IsSemiterm L n t) :
    formula L values offset (substs1 L t p) =
      substs1 L (term L values offset t) (formula L values offset p) := by
  unfold substs1
  rw [formula_bound_subst environment offset formed (IsSemitermVec.singleton.mpr witness)]
  congr 1
  simpa only [zero_add,terms_nil] using
    (terms_cons (values := values) (offset := offset) witness.isUTerm
      (show IsUTermVec L 0 (0 : V) from by simp))

theorem formula_free {values p : V}
    (environment : IsTermVec L (len values) values) (offset : V)
    (formed : IsSemiformula L 1 p) :
    formula L (^&0 ∷ termShiftVec L (len values) values) (offset+1) (free L p) =
      free L (formula L values offset p) := by
  have lifted : IsTermVec L (len (^&0 ∷ termShiftVec L (len values) values))
      (^&0 ∷ termShiftVec L (len values) values) := by
    simp [len_termShiftVec environment.isUTerm,environment.termShiftVec]
  rw [free,formula_substs1 (n := 0) lifted _ formed.shift (by simp),term_fvar,assign_cons_zero,
    formula_lift environment offset formed.isUFormula]
  rfl

/-- Eliminating the newest free parameter recovers the original quantifier
instance. The older parameters are shifted down by the same substitution. -/
theorem formula_instantiate_free {t p : V} (witness : IsTerm L t)
    (formed : IsSemiformula L 1 p) :
    formula L (t ∷ 0) 0 (free L p) = substs1 L t p := by
  have environment : IsTermVec L (len (t ∷ (0 : V))) (t ∷ 0) := by simp [witness]
  rw [free,formula_substs1 (n := 0) environment _ formed.shift (by simp),term_fvar,assign_cons_zero,
    formula_of_shift_cons _ _ _ formed.isUFormula,formula_identity formed.isUFormula]

end OpenTuring.FirstOrder.InternalFreeSubstitution
