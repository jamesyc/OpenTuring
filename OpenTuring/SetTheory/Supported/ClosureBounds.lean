module
public import OpenTuring.SetTheory.Supported.TokenClosures

/-! Coordinate closure cannot introduce a vertex above every original
vertex. The proof uses the actual decreasing coordinate relation. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem tokenClosure_vertex_bound {order : DefinableGlobalWellOrder V}
    {pool books level seed Q token : V} (closed : ClosedPool order pool) (index : level ∈ pool)
    (finite : InternallyFinite seed) (typed : seed ⊆ tokens pool level)
    (closure : TokenClosure pool books level seed Q) (member : token ∈ Q) :
    ∃ source ∈ seed, tokenVertex token = tokenVertex source ∨
      order.relation (tokenVertex token) (tokenVertex source) := by
  have invariant := tokenClosure_preserves closed index books finite typed closure
    (fun point => ∃ source ∈ seed, tokenVertex point = tokenVertex source ∨
      order.relation (tokenVertex point) (tokenVertex source))
    (by let _ := order.defined; unfold tokenVertex; definability)
    (fun point pointIn => ⟨point, pointIn, Or.inl rfl⟩)
    (by
      intro point _ bound child childIn
      obtain ⟨source, sourceIn, same | earlier⟩ := bound
      · exact ⟨source, sourceIn, Or.inr (same ▸ (coordinateChildren_spec closed index).2.2 child childIn)⟩
      · exact ⟨source, sourceIn, Or.inr (order.trans
          ((coordinateChildren_spec closed index).2.2 child childIn) earlier)⟩)
  exact invariant token member

theorem tokenClosure_below {order : DefinableGlobalWellOrder V}
    {pool books level seed Q token bound : V} (closed : ClosedPool order pool) (index : level ∈ pool)
    (finite : InternallyFinite seed) (typed : seed ⊆ tokens pool level)
    (closure : TokenClosure pool books level seed Q)
    (initial : ∀ source ∈ seed, order.relation (tokenVertex source) bound) (member : token ∈ Q) :
    order.relation (tokenVertex token) bound := by
  obtain ⟨source, sourceIn, same | earlier⟩ := tokenClosure_vertex_bound closed index finite typed closure member
  · exact same.symm ▸ initial source sourceIn
  · exact order.trans earlier (initial source sourceIn)

end OpenTuring.SetTheory.Supported
