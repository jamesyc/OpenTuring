module
public import OpenTuring.FirstOrder.InternalProof.Projection

/-! Universal inversion for actual internal derivations, preserving the cut
bound and allowing an arbitrary internal closed-bound-variable term. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem universal_inversion_height {bound height d p t context : V}
    (proof : HasHeight (∅ : Theory L) (CutAllowed L bound) height d)
    (matrix : IsSemiformula L 1 p) (term : IsTerm L t)
    (formed : IsFormulaSet L context) (sub : fstIdx d ⊆ insert (^∀ p) context) :
    DerivableBelow (∅ : Theory L) bound (insert (substs1 L t p) context) :=
  projection_inversion_height proof (.inr ⟨p,t,matrix,term,rfl,rfl⟩) formed sub

theorem DerivableBelow.invert_universal {bound p t context : V}
    (proof : DerivableBelow (∅ : Theory L) bound (insert (^∀ p) context)) (term : IsTerm L t) :
    DerivableBelow (∅ : Theory L) bound (insert (substs1 L t p) context) := by
  have data := IsFormulaSet.insert_iff.mp proof.valid
  have matrix : IsSemiformula L 1 p := by simpa using data.1
  obtain ⟨height,d,seq,annotated⟩ := DerivableAt.of_below proof
  exact universal_inversion_height annotated matrix term data.2 (by rw [seq])

end OpenTuring.FirstOrder.InternalProof
