module
public import NF130.Calibration
public import NF130.Interpretation.NFURefutation

/-! The weaker reverse direction uses guarded extensionality. This does not
turn an arbitrary refutation of pure NF into a halt. -/
@[expose] public section
namespace NF130
open FFL FFL.FirstOrder
open OpenTuring.Theory.NFU.Foundation

theorem nfu_infinity_model_of_nonhalting (no : ¬ machine.Halts) :
    ∃ (V : Type) (S : V → Prop) (mem : V → V → Prop), Nonempty V ∧
      OpenTuring.Theory.NFU.SetModel S mem ∧
      OpenTuring.SetTheory.Membership.AdjunctionInfinity mem :=
  Interpretation.nfu_infinity_of_not_generated (fun hit => no (halts_iff_generated_two.mpr hit))

theorem halting_of_nfu_infinity_refutation
    (h : withInfinity theory ⊢ (⊥ : Sentence language)) : machine.Halts :=
  halts_iff_generated_two.mpr (Interpretation.generated_of_nfu_infinity_refutation h)

end NF130
