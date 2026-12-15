module
public import OpenTuring.Theory.ZF.Adapters.ExpandedMembership
public import OpenTuring.Arithmetic.OmegaContext
public import OpenTuring.Theory.ZF.Adapters.Membership

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Logic.FirstOrder.Expanded

variable {V : Type u} {E : V → V → Prop}

instance : GuardedArithmeticBase E (ZFModel E) where
  operations h inhabited := h.operations (fun _ => Classical.choice inhabited)
  omega_exists h inhabited := h.omega (fun _ => Classical.choice inhabited)

/-- Supply the guarded reading from an ordinary ZF model, without adding Choice. -/
theorem GuardedArithmeticModel.ofZF (h : ZFModel E) :
    GuardedArithmeticModel E (fun _ _ => False) (ZFModel E) :=
  ⟨h, h.schemas⟩

end OpenTuring.Logic.FirstOrder.Expanded
