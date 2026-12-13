module
public import OpenTuring.SetTheory.Graphs.IncidenceSet

/-! The repeated-block anchor in the actual set-coded incidence graph. -/

@[expose] public section
namespace OpenTuring.SetTheory.Graph.IncidenceSet
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {arity : Nat} {N h : V} {P : V → Prop}

theorem repeatedAnchor (pDef : ℒₛₑₜ-predicate P) (transitive : IsTransitive N)
    (ordinal : IsOrdinal h) (inhabited : IsNonempty h)
    (bound : ¬h ≤# ℘ (outside (arity := arity) N P pDef)) :
    RepeatedAnchor h (outside (arity := arity) N P pDef)
      (carrier (arity := arity) N h P pDef) (tag N (arity + 2))
      (fun x y => ⟨x,y⟩ₖ ∈ edges (arity := arity) N h P pDef) where
  ordinal := ordinal
  inhabited := inhabited
  bound := bound
  definable := tag_definable _ _
  cover x := by
    simp only [carrier, mem_union_iff, mem_shapeImage, Shape.vertex, Vertex.Valid, encode]
    exact or_comm
  edges p hp q hq := edge_iff pDef transitive
    (v := .anchor p) (w := .anchor q) hp hq
  noEntry x hx p hp := by
    obtain ⟨s, notAnchor, a, ha, rfl⟩ := (mem_outside (arity := arity) N h P pDef x).mp hx
    intro edge
    have wrong := (edge_iff pDef transitive ha (v := s.vertex a) (w := .anchor p) hp).mp edge
    cases s <;> simp_all [Shape.vertex, Vertex.Edge, Vertex.kind]
  noExit p hp x hx := by
    obtain ⟨s, notAnchor, a, ha, rfl⟩ := (mem_outside (arity := arity) N h P pDef x).mp hx
    intro edge
    have wrong := (edge_iff pDef transitive
      (v := .anchor p) (w := s.vertex a) (RepeatedAnchor.base_in_domain hp) ha).mp edge
    cases s <;> simp_all [Shape.vertex, Vertex.Edge]
  loopless := edges_loopless pDef transitive

theorem exists_anchor (pDef : ℒₛₑₜ-predicate P) (transitive : IsTransitive N) :
    ∃ h : V, RepeatedAnchor h (outside (arity := arity) N P pDef)
      (carrier (arity := arity) N h P pDef) (tag N (arity + 2))
      (fun x y => ⟨x,y⟩ₖ ∈ edges (arity := arity) N h P pDef) := by
  obtain ⟨h, ordinal, bound⟩ :=
    OpenTuring.SetTheory.exists_ordinal_not_cardLE
      (℘ (outside (arity := arity) N P pDef))
  have inhabited : IsNonempty h := by
    by_contra empty
    have : h = ∅ := isEmpty_iff_eq_empty.mp (not_isNonempty_iff_isEmpty.mp empty)
    exact bound (this ▸ cardLE_empty _)
  exact ⟨h, repeatedAnchor pDef transitive ordinal inhabited bound⟩

end OpenTuring.SetTheory.Graph.IncidenceSet
