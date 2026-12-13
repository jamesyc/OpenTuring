module
public import OpenTuring.SetTheory.Graphs.IncidenceAnchor
public import OpenTuring.SetTheory.Graphs.IncidenceExtract
public import OpenTuring.SetTheory.Graphs.RelationalMap

/-! A strong multimap of the actual incidence graph induces a set-coded
injective self-map of its original domain preserving the encoded relation. -/

@[expose] public section
namespace OpenTuring.SetTheory.Graph.IncidenceSet
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {arity : Nat} {N h H : V} {P : V → Prop}

def Pull (N h H : V) (P : V → Prop) (v w : Vertex V arity) : Prop :=
  v.Valid N h P ∧ w.Valid N h P ∧ ⟨encode N v,encode N w⟩ₖ ∈ H

theorem pull_map (pDef : ℒₛₑₜ-predicate P) (transitive : IsTransitive N)
    (map : OpenTuring.Graph.TotalStrongMultimap
      (fun x => x ∈ carrier (arity := arity) N h P pDef)
      (fun x y => ⟨x,y⟩ₖ ∈ edges (arity := arity) N h P pDef)
      (fun x y => ⟨x,y⟩ₖ ∈ H)) :
    OpenTuring.Graph.TotalStrongMultimap (Vertex.Valid N h P) (Vertex.Edge h)
      (Pull (arity := arity) N h H P) where
  supported image := ⟨image.1, image.2.1⟩
  total v hv := by
    obtain ⟨y, image⟩ := map.total (encode N v) ((mem_carrier N h P pDef _).mpr ⟨v, hv, rfl⟩)
    obtain ⟨w, hw, rfl⟩ := (mem_carrier N h P pDef y).mp (map.supported image).2
    exact ⟨w, hv, hw, image⟩
  preserves edge imageV imageW :=
    (edge_iff pDef transitive imageV.2.1 imageW.2.1).mp
      (map.preserves ((edge_iff pDef transitive imageV.1 imageW.1).mpr edge)
        imageV.2.2 imageW.2.2)

theorem markers_fixed (pDef : ℒₛₑₜ-predicate P) (transitive : IsTransitive N)
    (anchor : RepeatedAnchor h (outside (arity := arity) N P pDef)
      (carrier (arity := arity) N h P pDef) (tag N (arity + 2))
      (fun x y => ⟨x,y⟩ₖ ∈ edges (arity := arity) N h P pDef))
    (map : OpenTuring.Graph.TotalStrongMultimap
      (fun x => x ∈ carrier (arity := arity) N h P pDef)
      (fun x y => ⟨x,y⟩ₖ ∈ edges (arity := arity) N h P pDef)
      (fun x y => ⟨x,y⟩ₖ ∈ H)) :
    ∀ k ∈ (ω : V), Pull (arity := arity) N h H P (.marker k) (.marker k) := by
  have typed := pull_map pDef transitive map
  have top : Pull (arity := arity) N h H P
      (.anchor (blockBase h)) (.anchor (blockBase h)) :=
    ⟨RepeatedAnchor.top_in_domain, RepeatedAnchor.top_in_domain,
      (anchor.top_fixed map _).mpr rfl⟩
  let S (k m : V) := Pull (arity := arity) N h H P (.marker k) (.marker m)
  have sDef : ℒₛₑₜ-relation S := by unfold S Pull Vertex.Valid encode tag; definability
  have markerMap : OpenTuring.Graph.TotalStrongMultimap
      (fun k : V => k ∈ (ω : V)) MarkerEdge S := {
    supported := fun image => ⟨image.1, image.2.1⟩
    total := fun k hk => by
      obtain ⟨v, image⟩ := typed.total (.marker k) hk
      obtain ⟨m, _, rfl⟩ := Vertex.marker_closed typed top image
      exact ⟨m, image⟩
    preserves := by
      intro k m u v edge imageK imageM
      exact typed.preserves (x := .marker k) (y := .marker m)
        (u := .marker u) (v := .marker v) edge imageK imageM }
  intro k hk
  obtain ⟨m, image⟩ := markerMap.total k hk
  have same := marker_rigid sDef markerMap k hk m image
  exact same ▸ image

theorem relational_map {n : Nat} (pDef : ℒₛₑₜ-predicate P) (transitive : IsTransitive N)
    (anchor : RepeatedAnchor h (outside (arity := n + 1) N P pDef)
      (carrier (arity := n + 1) N h P pDef) (tag N (n + 1 + 2))
      (fun x y => ⟨x,y⟩ₖ ∈ edges (arity := n + 1) N h P pDef))
    (map : OpenTuring.Graph.TotalStrongMultimap
      (fun x => x ∈ carrier (arity := n + 1) N h P pDef)
      (fun x y => ⟨x,y⟩ₖ ∈ edges (arity := n + 1) N h P pDef)
      (fun x y => ⟨x,y⟩ₖ ∈ H)) :
    ∃ j : V, RelationalSelfMap N (n + 1) P j ∧
      ∀ x y, ⟨x,y⟩ₖ ∈ j ↔ x ∈ N ∧ y ∈ N ∧ ⟨x,y⟩ₖ ∈ H := by
  have typed := pull_map pDef transitive map
  have markers := markers_fixed pDef transitive anchor map
  have total (x : V) (hx : x ∈ N) : ∃ y ∈ N, ⟨x,y⟩ₖ ∈ H := by
    obtain ⟨v, image⟩ := typed.total (.point x) hx
    obtain ⟨y, hy, rfl⟩ := Vertex.point_closed typed markers image
    exact ⟨y, hy, image.2.2⟩
  have unique (x : V) (hx : x ∈ N) (y : V) (hy : y ∈ N) (z : V) (hz : z ∈ N)
      (first : ⟨x,y⟩ₖ ∈ H) (second : ⟨x,z⟩ₖ ∈ H) : y = z :=
    Vertex.point_unique typed markers (0 : Fin (n + 1)) ⟨hx,hy,first⟩ ⟨hx,hz,second⟩
  obtain ⟨j, function, member⟩ := function_of_unique_fibers total unique
  refine ⟨j, ⟨function, ?_, ?_, ?_⟩, member⟩
  · intro x y z first second
    exact Vertex.point_injective typed markers (0 : Fin (n + 1))
      ((member x z).mp first) ((member y z).mp second)
  · intro x y u v first second contains
    exact typed.preserves (u := .point u) (v := .point v)
      (show Vertex.Edge h (.point x) (.point y) from contains)
      ((member x u).mp first) ((member y v).mp second)
  · intro source target inside holds images
    exact Vertex.preserves_relation typed markers source target inside holds
      (fun i => (member (source i) (target i)).mp (images i))

end OpenTuring.SetTheory.Graph.IncidenceSet
