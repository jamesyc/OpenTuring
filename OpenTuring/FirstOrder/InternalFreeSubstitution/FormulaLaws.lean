module
public import OpenTuring.FirstOrder.InternalFreeSubstitution.Formulas
public import OpenTuring.FirstOrder.InternalFreeSubstitution.VectorLaws

/-! Free-parameter substitution preserves logical shape and commutes with the
free-variable shift used by the internal sequent calculus. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalFreeSubstitution
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem formula_neg {values p : V} (environment : IsTermVec L (len values) values)
    (offset : V) (formed : IsUFormula L p) :
    formula L values offset (neg L p) = neg L (formula L values offset p) := by
  apply IsUFormula.induction1 𝚺 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p formed
  · definability
  · intro k R ts symbol args
    rw [neg_rel symbol args,formula_nrel _ _ symbol args,formula_rel _ _ symbol args,
      neg_rel symbol (terms_isUTerm environment offset args)]
  · intro k R ts symbol args
    rw [neg_nrel symbol args,formula_rel _ _ symbol args,formula_nrel _ _ symbol args,
      neg_nrel symbol (terms_isUTerm environment offset args)]
  · simp
  · simp
  · intro p q hp hq ihp ihq
    rw [neg_and hp hq,formula_or _ _ hp.neg hq.neg,formula_and _ _ hp hq,
      neg_and (formula_isUFormula environment offset hp) (formula_isUFormula environment offset hq),
      ihp,ihq]
  · intro p q hp hq ihp ihq
    rw [neg_or hp hq,formula_and _ _ hp.neg hq.neg,formula_or _ _ hp hq,
      neg_or (formula_isUFormula environment offset hp) (formula_isUFormula environment offset hq),
      ihp,ihq]
  · intro p hp ih
    rw [neg_all hp,formula_exs _ _ hp.neg,formula_all _ _ hp,
      neg_all (formula_isUFormula environment offset hp),ih]
  · intro p hp ih
    rw [neg_ex hp,formula_all _ _ hp.neg,formula_exs _ _ hp,
      neg_ex (formula_isUFormula environment offset hp),ih]

theorem formula_complexity {values p : V} (environment : IsTermVec L (len values) values)
    (offset : V) (formed : IsUFormula L p) :
    formulaComplexity L (formula L values offset p) = formulaComplexity L p := by
  apply IsUFormula.induction1 𝚺 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p formed
  · definability
  · intro k R ts symbol args
    rw [formula_rel _ _ symbol args,formulaComplexity_rel symbol args,
      formulaComplexity_rel symbol (terms_isUTerm environment offset args)]
  · intro k R ts symbol args
    rw [formula_nrel _ _ symbol args,formulaComplexity_nrel symbol args,
      formulaComplexity_nrel symbol (terms_isUTerm environment offset args)]
  · simp
  · simp
  · intro p q hp hq ihp ihq
    rw [formula_and _ _ hp hq,formulaComplexity_and hp hq,
      formulaComplexity_and (formula_isUFormula environment offset hp)
        (formula_isUFormula environment offset hq),ihp,ihq]
  · intro p q hp hq ihp ihq
    rw [formula_or _ _ hp hq,formulaComplexity_or hp hq,
      formulaComplexity_or (formula_isUFormula environment offset hp)
        (formula_isUFormula environment offset hq),ihp,ihq]
  · intro p hp ih
    rw [formula_all _ _ hp,formulaComplexity_all hp,
      formulaComplexity_all (formula_isUFormula environment offset hp),ih]
  · intro p hp ih
    rw [formula_exs _ _ hp,formulaComplexity_ex hp,
      formulaComplexity_ex (formula_isUFormula environment offset hp),ih]

theorem formula_identity {p : V} (formed : IsUFormula L p) : formula L 0 0 p = p := by
  apply IsUFormula.induction1 𝚺 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p formed
  · definability
  · intro k R ts symbol args
    rw [formula_rel _ _ symbol args,terms_identity args]
  · intro k R ts symbol args
    rw [formula_nrel _ _ symbol args,terms_identity args]
  · simp
  · simp
  · intro p q hp hq ihp ihq; rw [formula_and _ _ hp hq,ihp,ihq]
  · intro p q hp hq ihp ihq; rw [formula_or _ _ hp hq,ihp,ihq]
  · intro p hp ih; rw [formula_all _ _ hp,ih]
  · intro p hp ih; rw [formula_exs _ _ hp,ih]

theorem formula_shift {p : V} (formed : IsUFormula L p) : formula L 0 1 p = shift L p := by
  apply IsUFormula.induction1 𝚺 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p formed
  · definability
  · intro k R ts symbol args
    rw [formula_rel _ _ symbol args,shift_rel symbol args,terms_shift args]
  · intro k R ts symbol args
    rw [formula_nrel _ _ symbol args,shift_nrel symbol args,terms_shift args]
  · simp
  · simp
  · intro p q hp hq ihp ihq; rw [formula_and _ _ hp hq,shift_and hp hq,ihp,ihq]
  · intro p q hp hq ihp ihq; rw [formula_or _ _ hp hq,shift_or hp hq,ihp,ihq]
  · intro p hp ih; rw [formula_all _ _ hp,shift_all hp,ih]
  · intro p hp ih; rw [formula_exs _ _ hp,shift_exs hp,ih]

theorem formula_of_shift_cons (head tail offset : V) {p : V} (formed : IsUFormula L p) :
    formula L (head ∷ tail) offset (shift L p) = formula L tail offset p := by
  apply IsUFormula.induction1 𝚺 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p formed
  · definability
  · intro k R ts symbol args
    rw [shift_rel symbol args,formula_rel _ _ symbol args.termShiftVec,
      formula_rel _ _ symbol args,terms_of_shift_cons _ _ _ args]
  · intro k R ts symbol args
    rw [shift_nrel symbol args,formula_nrel _ _ symbol args.termShiftVec,
      formula_nrel _ _ symbol args,terms_of_shift_cons _ _ _ args]
  · simp
  · simp
  · intro p q hp hq ihp ihq
    rw [shift_and hp hq,formula_and _ _ hp.shift hq.shift,formula_and _ _ hp hq,ihp,ihq]
  · intro p q hp hq ihp ihq
    rw [shift_or hp hq,formula_or _ _ hp.shift hq.shift,formula_or _ _ hp hq,ihp,ihq]
  · intro p hp ih; rw [shift_all hp,formula_all _ _ hp.shift,formula_all _ _ hp,ih]
  · intro p hp ih; rw [shift_exs hp,formula_exs _ _ hp.shift,formula_exs _ _ hp,ih]

theorem formula_of_shift_nil (offset : V) {p : V} (formed : IsUFormula L p) :
    formula L 0 offset (shift L p) = formula L 0 (offset+1) p := by
  apply IsUFormula.induction1 𝚺 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p formed
  · definability
  · intro k R ts symbol args
    rw [shift_rel symbol args,formula_rel _ _ symbol args.termShiftVec,
      formula_rel _ _ symbol args,terms_of_shift_nil _ args]
  · intro k R ts symbol args
    rw [shift_nrel symbol args,formula_nrel _ _ symbol args.termShiftVec,
      formula_nrel _ _ symbol args,terms_of_shift_nil _ args]
  · simp
  · simp
  · intro p q hp hq ihp ihq
    rw [shift_and hp hq,formula_and _ _ hp.shift hq.shift,formula_and _ _ hp hq,ihp,ihq]
  · intro p q hp hq ihp ihq
    rw [shift_or hp hq,formula_or _ _ hp.shift hq.shift,formula_or _ _ hp hq,ihp,ihq]
  · intro p hp ih; rw [shift_all hp,formula_all _ _ hp.shift,formula_all _ _ hp,ih]
  · intro p hp ih; rw [shift_exs hp,formula_exs _ _ hp.shift,formula_exs _ _ hp,ih]

theorem formula_lift {values p : V} (environment : IsTermVec L (len values) values)
    (offset : V) (formed : IsUFormula L p) :
    formula L (^&0 ∷ termShiftVec L (len values) values) (offset+1) (shift L p) =
      shift L (formula L values offset p) := by
  apply IsUFormula.induction1 𝚺 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p formed
  · definability
  · intro k R ts symbol args
    rw [shift_rel symbol args,formula_rel _ _ symbol args.termShiftVec,
      formula_rel _ _ symbol args,shift_rel symbol (terms_isUTerm environment offset args),
      terms_lift environment offset args]
  · intro k R ts symbol args
    rw [shift_nrel symbol args,formula_nrel _ _ symbol args.termShiftVec,
      formula_nrel _ _ symbol args,shift_nrel symbol (terms_isUTerm environment offset args),
      terms_lift environment offset args]
  · simp
  · simp
  · intro p q hp hq ihp ihq
    rw [shift_and hp hq,formula_and _ _ hp.shift hq.shift,formula_and _ _ hp hq,
      shift_and (formula_isUFormula environment offset hp) (formula_isUFormula environment offset hq),
      ihp,ihq]
  · intro p q hp hq ihp ihq
    rw [shift_or hp hq,formula_or _ _ hp.shift hq.shift,formula_or _ _ hp hq,
      shift_or (formula_isUFormula environment offset hp) (formula_isUFormula environment offset hq),
      ihp,ihq]
  · intro p hp ih
    rw [shift_all hp,formula_all _ _ hp.shift,formula_all _ _ hp,
      shift_all (formula_isUFormula environment offset hp),ih]
  · intro p hp ih
    rw [shift_exs hp,formula_exs _ _ hp.shift,formula_exs _ _ hp,
      shift_exs (formula_isUFormula environment offset hp),ih]

end OpenTuring.FirstOrder.InternalFreeSubstitution
