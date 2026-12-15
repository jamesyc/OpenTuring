module
public import OpenTuring.FirstOrder.InternalHerbrand.Extraction
public import OpenTuring.FirstOrder.InternalProof.CutElimination

/-! Normalization and Herbrand extraction of arbitrary internally coded
logical proofs and finite-theory refutations. Both transformations construct
actual derivation codes in the same arithmetic model. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalHerbrand
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open InternalProof

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem normalize_and_extract {s : V} (proof : Derivable (∅ : Theory L) s)
    (shape : PrefixSequent L s) : Expanded L s :=
  extract_sequent (cut_elimination proof) shape

theorem expand_refutation {T : Theory L} [T.Δ₁] {context : V}
    (formed : IsFormulaSet L context) (closed : setShift L context = context)
    (shape : PrefixSequent L context)
    (axioms : ∀ p ∈ T.Δ₁Class (V := V), neg L p ∈ context)
    (proof : Provable T (^⊥ : V)) : Expanded L context :=
  extract_sequent (discharge_and_normalize formed closed axioms proof) shape

end OpenTuring.FirstOrder.InternalHerbrand
