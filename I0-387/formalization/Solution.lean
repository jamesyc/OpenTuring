module
public import I0_387.Independence
public import OpenTuring.Theory.I0.ArithmeticConsequences

public section
namespace I0_387.Standalone
open OpenTuring.Theory.I0

/-- Independence for the published literal machine and I₀ sentence. -/
theorem exactClaim : ExactClaim :=
  exactClaim_of_consistency nonhalting_of_consistency fun h proof =>
    unprovable_of_rank_consistency (OpenTuring.Theory.I0.Iteration.rank_choice_consistency_of_i0 h)
      (rankChoice_proves_negation (φ := arithmeticHalting.val) proof)

end I0_387.Standalone
