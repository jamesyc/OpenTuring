module
public import NF130.Nonhalting
public import NF130.NFUBridge

/-! An explicit sufficient transfer for the outstanding reverse implication.
The transfer between theories is a premise, not a theorem in this file. -/
@[expose] public section
namespace NF130
open FFL FFL.FirstOrder
open OpenTuring.Theory.NFU.Foundation

theorem halts_iff_nf_refutation_of_transfer
    (transfer : OpenTuring.Theory.NF.Axiom.Derives .bot →
      withInfinity theory ⊢ (⊥ : Sentence language)) :
    machine.Halts ↔ OpenTuring.Theory.NF.Axiom.Derives .bot :=
  ⟨refutation_of_halting, fun h => halting_of_nfu_infinity_refutation (transfer h)⟩

end NF130
