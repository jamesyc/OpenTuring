module

public import ZF171.Logic.History
public import ZF171.Machine
public import OpenTuring.Logic.BinaryHaltingFormula

open OpenTuring.Logic.Membership

@[expose] public section

namespace ZF171.Logic

open OpenTuring.Theory.ZF
open OpenTuring.Logic.Membership.UncheckedSetFormula
open OpenTuring.SetTheory.Arithmetic

/-- The first-order membership sentence whose ZF provability is at issue. -/
def H171 : Formula :=
  finBinaryHalting (Transition.toBinary table) 0

private theorem missingRow_iff {V : Type u} (E : V → V → Prop)
    (c : OpenTuring.Logic.FirstOrder.Internal.Configuration V) :
    MissingBinaryRow E Fin.val (Transition.toBinary table) c ↔
      ∃ t, Numeral E 120 c.state ∧ BitCons E false t c.right := by
  constructor
  · rintro ⟨q, b, t, missing, state, bit⟩
    obtain ⟨hq, hb⟩ := (halt_iff_control q b).mp (Option.map_eq_none_iff.mp missing)
    rw [hq] at state
    rw [hb] at bit
    exact ⟨t, state, bit⟩
  · rintro ⟨t, state, bit⟩
    exact ⟨120, false, t, Option.map_eq_none_iff.mpr
      ((halt_iff_control 120 false).mpr ⟨rfl, rfl⟩), state, bit⟩

/-- Its truth in any membership structure is precisely the model-internal run predicate. -/
theorem haltFormula_eval {V : Type u} (E : V → V → Prop) (s : Nat → V) :
    eval E H171 s ↔ RunSemantics.InternalHalts E := by
  rw [H171, eval_finBinaryHalting]
  simp only [RunSemantics.InternalHalts, RunSemantics.step, HaltingHistory, BlankStart,
    Fin.val_zero, ite_true, missingRow_iff]

theorem H171_represents : RunSemantics.RepresentsHalting H171 :=
  ⟨finBinaryHalting_closed _ _, fun _ E _ _ s => haltFormula_eval E s⟩

/-- The independence target. This declaration specifies a proposition. -/
def IndependenceGoal : Prop :=
  (Consistent → ¬ Provable (Neg H171)) ∧
  (ArithmeticSigma1Sound.{0} → ¬ Provable H171 ∧ ¬ Provable (Neg H171))

end ZF171.Logic
