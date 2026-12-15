module
public import OpenTuring.FirstOrder.InternalBooleanEvaluation.Basic

/-! Boolean and renaming laws for the actual internal evaluator. The
renaming hypothesis applies to atomic keys, so a numerical grounding can
make the table stable without requiring syntactic free-variable identities. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalBooleanEvaluation.AtomicKey
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable (a : AtomicKey L V) (table : V)

theorem eval_boolean {p : V} : IsUFormula L p → a.eval table p = 0 ∨ a.eval table p = 1 := by
  classical
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · definability
  · intro k r ts hr ht
    rw [a.eval_rel table hr ht]
    split_ifs <;> simp
  · intro k r ts hr ht
    rw [a.eval_nrel table hr ht]
    split_ifs <;> simp
  · simp
  · simp
  · intro p q hp hq _ _
    rw [a.eval_and table hp hq]
    unfold bitAnd
    split_ifs <;> simp
  · intro p q hp hq _ _
    rw [a.eval_or table hp hq]
    unfold bitOr
    split_ifs <;> simp
  · intro p hp _
    simp [a.eval_all table hp]
  · intro p hp _
    simp [a.eval_exs table hp]

theorem eval_neg_one {p : V} : IsUFormula L p →
    (a.eval table (neg L p) = 1 ↔ a.eval table p ≠ 1) := by
  classical
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · definability
  · intro k r ts hr ht
    rw [neg_rel hr ht,a.eval_rel table hr ht,a.eval_nrel table hr ht]
    split_ifs <;> simp
  · intro k r ts hr ht
    rw [neg_nrel hr ht,a.eval_rel table hr ht,a.eval_nrel table hr ht]
    split_ifs <;> simp
  · simp
  · simp
  · intro p q hp hq ihp ihq
    rw [neg_and hp hq,a.eval_or table hp.neg hq.neg,a.eval_and table hp hq]
    simp only [ne_eq,bitOr_one_iff,bitAnd_one_iff,ihp,ihq]
    tauto
  · intro p q hp hq ihp ihq
    rw [neg_or hp hq,a.eval_and table hp.neg hq.neg,a.eval_or table hp hq]
    simp only [ne_eq,bitOr_one_iff,bitAnd_one_iff,ihp,ihq]
    tauto
  · intro p hp _
    simp [neg_all hp,a.eval_exs table hp.neg,a.eval_all table hp]
  · intro p hp _
    simp [neg_ex hp,a.eval_all table hp.neg,a.eval_exs table hp]

theorem eval_shift (stable : a.ShiftInvariant) {p : V} :
    IsUFormula L p → a.eval table (shift L p) = a.eval table p := by
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · definability
  · intro k r ts hr ht
    simp only [shift_rel hr ht,a.eval_rel table hr ht.termShiftVec,a.eval_rel table hr ht]
    rw [stable k r ts hr ht]
  · intro k r ts hr ht
    simp only [shift_nrel hr ht,a.eval_nrel table hr ht.termShiftVec,a.eval_nrel table hr ht]
    rw [stable k r ts hr ht]
  · simp
  · simp
  · intro p q hp hq ihp ihq
    simp [hp,hq,a.eval_and table,ihp,ihq]
  · intro p q hp hq ihp ihq
    simp [hp,hq,a.eval_or table,ihp,ihq]
  · intro p hp _
    simp [hp,a.eval_all table]
  · intro p hp _
    simp [hp,a.eval_exs table]

end OpenTuring.FirstOrder.InternalBooleanEvaluation.AtomicKey
