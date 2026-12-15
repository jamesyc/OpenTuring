module
public import OpenTuring.Logic.SetGraphs

/-! Iteration as the intersection of internal graphs closed under a step.
This definition quantifies over represented graphs and makes no assumption
about externally finite iteration or arbitrary external subsets. -/
@[expose] public section

namespace OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic

variable {V : Type u}

def IterationClosed (E : V → V → Prop) (domain : V)
    (succ : V → V) (step : V → V → V) (parameter graph : V) : Prop :=
  ∀ n x, E n domain → At E graph n x → At E graph (succ n) (step parameter x)

def Iterates (E : V → V → Prop) (domain zero : V)
    (succ base : V → V) (step : V → V → V) (parameter n x : V) : Prop :=
  ∀ graph, At E graph zero (base parameter) →
    IterationClosed E domain succ step parameter graph → At E graph n x

namespace Iterates
variable {E : V → V → Prop} {domain zero : V}
  {succ base : V → V} {step : V → V → V} {parameter n x : V}

theorem first (parameter : V) : Iterates E domain zero succ base step parameter zero (base parameter) :=
  fun _ seed _ => seed

theorem next (member : E n domain) (previous : Iterates E domain zero succ base step parameter n x) :
    Iterates E domain zero succ base step parameter (succ n) (step parameter x) :=
  fun graph seed closed => closed n x member (previous graph seed closed)

end Iterates
end OpenTuring.SetTheory.Membership
