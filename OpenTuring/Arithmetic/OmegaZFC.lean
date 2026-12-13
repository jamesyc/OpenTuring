module
public import OpenTuring.Arithmetic.OmegaZF
public import OpenTuring.SetTheory.ExpandedZFCContext

@[expose] public section

namespace OpenTuring.Logic.FirstOrder.Expanded

variable {V : Type u} {E : V → V → Prop}

/-- The ZFC preset supplies the same arithmetic capabilities as its ZF reduct. -/
instance : GuardedArithmeticBase E (ZFCModel E) where
  operations h inhabited := h.zf.operations (fun _ => Classical.choice inhabited)
  omega_exists h inhabited := h.zf.omega (fun _ => Classical.choice inhabited)

end OpenTuring.Logic.FirstOrder.Expanded
