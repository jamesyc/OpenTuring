module
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Compiler
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.SchedulerComplete
@[expose] public section

namespace OpenTuring.Calculus.CGB2.BeforeAX.Internal
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) {E : AxiomPrefix A}
include hPA

/-- Actual coded enumeration halts on every internally compiled contradiction,
including proofs whose certificates and execution lengths are nonstandard. -/
theorem halts_of_compiles (reset : Reset E)
    (proof : Compiles E (ofNatA A 1)) : Halts E :=
  halts_of_halting_word hPA (halting_word hPA reset proof)

theorem halts_of_cProof (reset : Reset E)
    (proof : CProofA A (ofNatA A 1)) : Halts E :=
  halts_of_halting_word hPA (proof_halting_word hPA reset proof)

end OpenTuring.Calculus.CGB2.BeforeAX.Internal
