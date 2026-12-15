module
public import OpenTuring.FirstOrder.InternalHerbrand.Instances
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Typed

/-! A typed elimination interface for actual finite Herbrand certificates.
The witness is an arbitrary internal term, not a standard term quotation. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalHerbrand.Instance
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem existential {p q : V} (h : Instance L (^∃ p) q) :
    ∃ t, IsTerm L t ∧ Instance L (substs1 L t p) q := by
  rcases h.cases with eq | ⟨body,term,eq,formed,typed,next⟩
  · have shape := h.conclusion_quantifierFree
    rw [←eq] at shape
    have formed : IsSemiformula L 1 p := by
      simpa using h.source_formed
    change prefixShape L (^∃ p) = 0 at shape
    rw [prefixShape_exs formed.isUFormula] at shape
    exact (existentialShape_ne_zero _ shape).elim
  · have same : p = body := by simpa using eq
    subst body
    exact ⟨term,typed,next⟩

theorem typed_existential (p : Bootstrapping.Semiformula V L 1) {q : V}
    (h : Instance L (∃¹ p).val q) :
    ∃ t : Bootstrapping.Term V L, Instance L (p.subst ![t]).val q := by
  obtain ⟨term,typed,next⟩ := h.existential
  exact ⟨⟨term,typed⟩,by simpa [substs1] using next⟩

end OpenTuring.FirstOrder.InternalHerbrand.Instance
