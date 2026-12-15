module
public import OpenTuring.FirstOrder.RelationalCodeInclusion
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic

/-! Substitution and sequent shifting commute with code-preserving relational
inclusion, including nonstandard formulas, vectors, and variable indices. -/
@[expose] public section
namespace OpenTuring.FirstOrder.RelationalCodeInclusion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {S T : Language} [S.Encodable] [S.LORDefinable] [T.Encodable] [T.LORDefinable]
variable [RelationalLanguage S V]

omit [RelationalLanguage S V] in
theorem qVec_utermVec {k w : V} (valid : IsUTermVec S k w) :
    IsUTermVec S (len (qVec S w)) (qVec S w) := by
  rw [len_qVec valid]
  unfold qVec
  rw [←valid.lh]
  exact valid.termBShiftVec.adjoin (by simp)

variable (relations : ∀ k r : V, S.IsRel k r → T.IsRel k r)

include relations in
theorem subst_eq {n p k w : V} (valid : IsSemiformula S n p) (arguments : IsUTermVec S k w) :
    subst S w p = subst T w p := by
  have general : ∀ {n p : V}, IsSemiformula S n p →
      ∀ w, IsUTermVec S (len w) w → subst S w p = subst T w p := by
    apply IsSemiformula.pi1_structural_induction
      (P := fun _ p => ∀ w, IsUTermVec S (len w) w → subst S w p = subst T w p)
      (by definability)
    · intro n k r v hr hv w _
      rw [substs_rel hr hv.isUTerm,substs_rel (relations k r hr) (utermVec hv.isUTerm),
        termSubstVec_eq (T := T) w hv.isUTerm]
    · intro n k r v hr hv w _
      rw [substs_nrel hr hv.isUTerm,substs_nrel (relations k r hr) (utermVec hv.isUTerm),
        termSubstVec_eq (T := T) w hv.isUTerm]
    · intro n w _; simp
    · intro n w _; simp
    · intro n p q hp hq ihp ihq w hw
      rw [substs_and hp.isUFormula hq.isUFormula,
        substs_and (formula relations hp).isUFormula (formula relations hq).isUFormula,
        ihp w hw,ihq w hw]
    · intro n p q hp hq ihp ihq w hw
      rw [substs_or hp.isUFormula hq.isUFormula,
        substs_or (formula relations hp).isUFormula (formula relations hq).isUFormula,
        ihp w hw,ihq w hw]
    · intro n p hp ih w hw
      rw [substs_all hp.isUFormula,substs_all (formula relations hp).isUFormula,
        ←qVec_eq (T := T) hw,ih (qVec S w) (qVec_utermVec hw)]
    · intro n p hp ih w hw
      rw [substs_ex hp.isUFormula,substs_ex (formula relations hp).isUFormula,
        ←qVec_eq (T := T) hw,ih (qVec S w) (qVec_utermVec hw)]
  exact general valid w (by simpa only [arguments.lh] using arguments)

include relations in
theorem substs1_eq {n p t : V} (valid : IsSemiformula S n p) (argument : IsUTerm S t) :
    substs1 S t p = substs1 T t p := by
  change subst S (?[t] : V) p = subst T (?[t] : V) p
  exact subst_eq relations valid (IsUTermVec.adjoin₁_iff.mpr argument)

include relations in
theorem free_eq {p : V} (valid : IsSemiformula S 1 p) : free S p = free T p := by
  unfold free
  rw [←shift_eq relations valid]
  exact substs1_eq relations (IsSemiformula.shift_iff.mpr valid) (by simp)

include relations in
theorem formulaSet {s : V} (valid : IsFormulaSet S s) : IsFormulaSet T s :=
  fun p hp => formula relations (valid p hp)

include relations in
theorem setShift_eq {s : V} (valid : IsFormulaSet S s) : setShift S s = setShift T s := by
  apply mem_ext
  intro y
  simp only [mem_setShift_iff]
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  rw [shift_eq relations (valid p hp)]

end OpenTuring.FirstOrder.RelationalCodeInclusion
