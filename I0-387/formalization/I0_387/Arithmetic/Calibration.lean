module
public import I0_387.Arithmetic.Search387
public import I0_387.Arithmetic.SearchCalibration
public import OpenTuring.Arithmetic.Offset.StandardRun

@[expose] public section

namespace I0_387Native

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.Arithmetic.Machine.Offset
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- The literal machine searches the revised proof calculus in every model of PA. -/
theorem pa_halts_iff_refutable :
    𝗣𝗔 ⊢ (haltsDef I0_387.offsetMachine).val 🡘 CalculusConfig.revised.refutable.val :=
  Search.pa_calibration _ _ (fun _ => Program.searchRuntime) (fun _ => ProofCommands.refutation_candidate)

/-- In the standard arithmetic model, the actual blank run halts exactly
when there is a finite coded refutation of the emitted calculus. -/
theorem offsetBlankHalts_iff_refutation :
    I0_387.offsetBlankHalts ↔ CalculusConfig.revised.Prov (1 : Nat) :=
  (haltsDef_nat I0_387.offsetMachine).symm.trans (Search.halting_iff Program.searchRuntime ProofCommands.refutation_candidate)

end I0_387Native
