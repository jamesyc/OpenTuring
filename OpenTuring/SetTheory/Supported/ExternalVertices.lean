module
public import OpenTuring.SetTheory.Supported.IncidenceBoundaries

/-! Vertices of a represented outside configuration on one path.  The
old range is removed before any forbidden incidence is requested. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def externalVertices (graph outside path : V)
    (P : V → Prop) (defined : ℒₛₑₜ-predicate[V] P) : V :=
  vertexSet (sep outside
    (fun token => token ∉ range graph ∧ tokenPath token = path ∧ P (tokenVertex token))
    (by let _ := defined; unfold tokenPath tokenVertex; definability))

theorem mem_externalVertices (graph outside path : V)
    (P : V → Prop) (defined : ℒₛₑₜ-predicate[V] P) (vertex : V) :
    vertex ∈ externalVertices graph outside path P defined ↔
      ∃ token ∈ outside, token ∉ range graph ∧ tokenPath token = path ∧
        P (tokenVertex token) ∧ vertex = tokenVertex token := by
  rw [externalVertices, mem_vertexSet]
  constructor
  · rintro ⟨token, member, same⟩
    obtain ⟨inside, fresh, path, holds⟩ := mem_sep_iff.mp member
    exact ⟨token, inside, fresh, path, holds, same⟩
  · rintro ⟨token, inside, fresh, path, holds, same⟩
    exact ⟨token, mem_sep_iff.mpr ⟨inside, fresh, path, holds⟩, same⟩

theorem externalVertices_in_pool {order : DefinableGlobalWellOrder V}
    {pool level graph outside path : V} (closed : ClosedPool order pool)
    (inside : outside ∈ pool) (typed : ∀ token ∈ outside, TokenAt pool level token)
    (P : V → Prop) (defined : ℒₛₑₜ-predicate[V] P) :
    externalVertices graph outside path P defined ∈ pool := by
  apply vertexSet_in_pool closed (closed.subsets _ inside _ (fun _ member => (mem_sep_iff.mp member).1))
  exact fun token member => typed token (mem_sep_iff.mp member).1

theorem externalVertices_property {graph outside path vertex : V}
    (P : V → Prop) (defined : ℒₛₑₜ-predicate[V] P)
    (member : vertex ∈ externalVertices graph outside path P defined) : P vertex := by
  obtain ⟨token, _, _, _, holds, rfl⟩ := (mem_externalVertices graph outside path P defined vertex).mp member
  exact holds

theorem externalVertices_avoids_range {pool level graph outside path image : V}
    (typed : ∀ token ∈ outside, TokenAt pool level token)
    (imageType : TokenAt pool level image) (imageIn : image ∈ range graph)
    (imagePath : tokenPath image = path) (P : V → Prop) (defined : ℒₛₑₜ-predicate[V] P) :
    tokenVertex image ∉ externalVertices graph outside path P defined := by
  intro member
  obtain ⟨token, tokenIn, tokenOut, samePath, _, sameVertex⟩ :=
    (mem_externalVertices graph outside path P defined _).mp member
  have same := imageType.eq_of_vertex_path (typed token tokenIn) sameVertex (imagePath.trans samePath.symm)
  exact tokenOut (same ▸ imageIn)

end OpenTuring.SetTheory.Supported
