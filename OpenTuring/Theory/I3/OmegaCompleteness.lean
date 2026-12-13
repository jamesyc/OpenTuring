module
public import OpenTuring.Arithmetic.OmegaZFC
public import OpenTuring.Arithmetic.OmegaPeano
public import OpenTuring.Theory.I3.Completeness

open OpenTuring.Logic.Membership
@[expose] public section

open OpenTuring.Theory.I3

namespace OpenTuring.Theory.I3

open OpenTuring.Logic.FirstOrder
open OpenTuring.Logic.FirstOrder.Expanded (OmegaDomain)

/-- Prove a closed sentence by working in the internal naturals of each
source model. The domain supplied to the caller may be nonstandard. -/
theorem provable_of_omega_models {H : Formula} (closed : Closed H)
    (valid : ∀ (V : Type) (E : V → V → Prop) (inhabited : Nonempty V) (model : ZFCI3Model E)
      (env : Nat → V), OmegaDomain (OpenTuring.Logic.FirstOrder.Expanded.zfcExpansion model.zfc) inhabited →
      eval E H env) : ZFCI3Provable H := by
  apply zfci3_complete closed
  intro V E inhabited model env
  obtain ⟨w, omega⟩ := model.zfc.zf.omega env
  exact valid V E inhabited model env ⟨w, omega⟩

end OpenTuring.Theory.I3
