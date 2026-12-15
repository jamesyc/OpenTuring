module
public import OpenTuring.FirstOrder.InternalProof.Projection

/-! Conjunction inversion for internally coded proofs. The cut bound is
preserved; the output is an actual derivation, with no external induction on
the possibly nonstandard input proof. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem conjunction_inversion_height {bound height d p q selected context : V}
    (proof : HasHeight (∅ : Theory L) (CutAllowed L bound) height d)
    (left : IsFormula L p) (right : IsFormula L q) (choice : selected = p ∨ selected = q)
    (formed : IsFormulaSet L context) (sub : fstIdx d ⊆ insert (p ^⋏ q) context) :
    DerivableBelow (∅ : Theory L) bound (insert selected context) :=
  projection_inversion_height proof (.inl ⟨p,q,left,right,rfl,choice⟩) formed sub

theorem DerivableBelow.invert_conjunction {bound p q context : V}
    (proof : DerivableBelow (∅ : Theory L) bound (insert (p ^⋏ q) context)) :
    DerivableBelow (∅ : Theory L) bound (insert p context) ∧
    DerivableBelow (∅ : Theory L) bound (insert q context) := by
  have data := IsFormulaSet.insert_iff.mp proof.valid
  have parts := IsSemiformula.and.mp data.1
  obtain ⟨height,d,seq,annotated⟩ := DerivableAt.of_below proof
  exact ⟨conjunction_inversion_height annotated parts.1 parts.2 (Or.inl rfl) data.2
      (by rw [seq]),
    conjunction_inversion_height annotated parts.1 parts.2 (Or.inr rfl) data.2
      (by rw [seq])⟩

end OpenTuring.FirstOrder.InternalProof
