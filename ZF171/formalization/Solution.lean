module

public import ZF171.Nonhalting
public import ZF171.Calibration.Independence
public import ZF171.StatementTransport

/-! Compared theorems for the literal machine. Both unprovability
directions refer to the same explicit first-order sentence H171. -/

@[expose] public section

namespace ZF171
open ZF171.Statement.Theory StatementTransport

private theorem published_represents_halting : Logic.RepresentsHalting (ToPublished.formula Logic.H171) := by
  obtain ⟨closed, represents⟩ := Logic.H171_represents
  refine ⟨(ToPublished.bound _ 0).mpr closed, ?_⟩
  intro V E hn hM s
  exact (ToPublished.eval _ E s).trans
    ((represents V E hn (ToPublished.model hM) s).trans (internalHalts E).symm)

private theorem published_positive_unprovable : ¬ Provable (ToPublished.formula Logic.H171) :=
  fun h => Logic.not_provable_of_nonhalting nonhalting ((provable_iff _).mp h)

private theorem published_negative_unprovable (h : Consistent) :
    ¬ Provable (Neg (ToPublished.formula Logic.H171)) :=
  fun hp => Logic.negative_of_consistent (consistent h)
    ((provable_iff (OpenTuring.Logic.Membership.Neg Logic.H171)).mp hp)

/-- ZF has no proof of the explicit closed halting sentence constructed from the table. -/
theorem unprovable_halting_sentence :
    ∃ H : Formula, ZF171.Logic.RepresentsHalting H ∧ ¬ Provable H :=
  ⟨_, published_represents_halting, published_positive_unprovable⟩

/-- ZF192-style two-sided independence for the supplied ZF171 table. -/
theorem two_sided_independence :
    ∃ H : Formula, ZF171.Logic.RepresentsHalting H ∧
      (Consistent → ¬ Provable (Neg H)) ∧
      (ArithmeticSigma1Sound → ¬ Provable H ∧ ¬ Provable (Neg H)) :=
  ⟨_, published_represents_halting, published_negative_unprovable,
    fun hs => ⟨published_positive_unprovable,
      published_negative_unprovable (published_consistent_of_soundness hs)⟩⟩

end ZF171
