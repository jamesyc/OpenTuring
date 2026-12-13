module
public import OpenTuring.SetTheory.Graphs.Incidence
public import Mathlib.Tactic.DeriveFintype

/-! Realizing the finite relational incidence graph as one set of vertices
and one set of ordered pairs in an arbitrary ZF model. -/

@[expose] public section

namespace OpenTuring.SetTheory.Graph
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

inductive Shape (arity : Nat)
  | point | copy (i : Fin arity) | tuple | marker | anchor
  deriving DecidableEq, Fintype

namespace Shape
def vertex {V : Type} {arity : Nat} : Shape arity → V → Vertex V arity
  | .point, x => .point x
  | .copy i, x => .copy i x
  | .tuple, x => .tuple x
  | .marker, x => .marker x
  | .anchor, x => .anchor x

theorem covers {V : Type} {arity : Nat} (v : Vertex V arity) :
    ∃ s : Shape arity, ∃ x : V, v = s.vertex x := by
  cases v with
  | point x => exact ⟨.point, x, rfl⟩
  | copy i x => exact ⟨.copy i, x, rfl⟩
  | tuple x => exact ⟨.tuple, x, rfl⟩
  | marker x => exact ⟨.marker, x, rfl⟩
  | anchor x => exact ⟨.anchor, x, rfl⟩
end Shape

namespace IncidenceSet
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {arity : Nat}

noncomputable def tag (N : V) (i : Nat) (x : V) : V := ⟨N,⟨(i : V),x⟩ₖ⟩ₖ

theorem tag_definable (N : V) (i : Nat) : ℒₛₑₜ-function₁ (tag N i) := by
  unfold tag
  definability

@[simp] theorem tag_eq_iff (N : V) (i j : Nat) (x y : V) :
    tag N i x = tag N j y ↔ i = j ∧ x = y := by
  simp [tag, kpair_iff, natCast_injective.eq_iff]

theorem tag_not_mem {N : V} (transitive : IsTransitive N) (i : Nat) (x : V) :
    tag N i x ∉ N := by
  intro inside
  have singleton : ({N} : V) ∈ tag N i x := by simp [tag, kpair]
  exact mem_irrefl N (transitive.transitive _ (transitive.transitive _ inside _ singleton) N (by simp))

noncomputable def encode (N : V) : Vertex V arity → V
  | .point x => x
  | .copy i x => tag N (i.val + 1) x
  | .tuple x => tag N (arity + 1) x
  | .marker x => tag N 0 x
  | .anchor x => tag N (arity + 2) x

theorem encode_shape_definable (N : V) (s : Shape arity) :
    ℒₛₑₜ-function₁ (fun x : V => encode N (s.vertex x)) := by
  cases s <;> first | exact tag_definable _ _ | exact .projection 0

theorem encode_injective {N h : V} {P : V → Prop} (transitive : IsTransitive N)
    {v w : Vertex V arity} (hv : v.Valid N h P) (hw : w.Valid N h P)
    (same : encode N v = encode N w) : v = w := by
  cases v <;> cases w
  all_goals simp only [encode, Vertex.Valid] at hv hw same
  case point.point x y => exact congrArg Vertex.point same
  all_goals try first
    | exact False.elim (tag_not_mem transitive _ _ (same ▸ hv))
    | exact False.elim (tag_not_mem transitive _ _ (same.symm ▸ hw))
  all_goals obtain ⟨tags, payload⟩ := (tag_eq_iff _ _ _ _ _).mp same
  all_goals first
    | cases payload; rfl
    | rename_i i x j y
      have ij : i = j := Fin.ext (by omega)
      cases ij
      cases payload
      rfl
    | omega

noncomputable def unionList : List V → V
  | [] => ∅
  | x :: xs => x ∪ unionList xs

@[simp] theorem mem_unionList (sets : List V) (x : V) :
    x ∈ unionList sets ↔ ∃ S ∈ sets, x ∈ S := by
  induction sets with
  | nil => simp [unionList]
  | cons S sets ih => simp [unionList, ih]

noncomputable def shapeSet (N h : V) (P : V → Prop) (pDef : ℒₛₑₜ-predicate P) :
    Shape arity → V
  | .point => N
  | .copy _ => N
  | .tuple => sep (tupleSpace N arity) P pDef
  | .marker => ω
  | .anchor => blockDomain h

@[simp] theorem mem_shapeSet (N h : V) (P : V → Prop) (pDef : ℒₛₑₜ-predicate P)
    (s : Shape arity) (x : V) :
    x ∈ shapeSet N h P pDef s ↔ (s.vertex x).Valid N h P := by
  cases s <;> simp [shapeSet, Vertex.Valid, Shape.vertex]

noncomputable def shapeImage (N h : V) (P : V → Prop) (pDef : ℒₛₑₜ-predicate P)
    (s : Shape arity) : V :=
  repl (fun x => encode N (s.vertex x)) (encode_shape_definable N s) (shapeSet N h P pDef s)

@[simp] theorem mem_shapeImage (N h : V) (P : V → Prop) (pDef : ℒₛₑₜ-predicate P)
    (s : Shape arity) (y : V) :
    y ∈ shapeImage N h P pDef s ↔ ∃ x, (s.vertex x).Valid N h P ∧ y = encode N (s.vertex x) := by
  simp [shapeImage]

noncomputable def outside (N : V) (P : V → Prop) (pDef : ℒₛₑₜ-predicate P) : V :=
  unionList (Finset.univ.toList.map fun s : Shape arity =>
    if s = .anchor then ∅ else shapeImage N 0 P pDef s)

theorem mem_outside (N h : V) (P : V → Prop) (pDef : ℒₛₑₜ-predicate P) (x : V) :
    x ∈ outside (arity := arity) N P pDef ↔
      ∃ s : Shape arity, s ≠ .anchor ∧ ∃ y, (s.vertex y).Valid N h P ∧ x = encode N (s.vertex y) := by
  simp only [outside, mem_unionList, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨S, ⟨s, rfl⟩, hs⟩
    by_cases isAnchor : s = .anchor
    · simp [isAnchor] at hs
    · rw [ite_eq_right isAnchor, mem_shapeImage] at hs
      refine ⟨s, isAnchor, ?_⟩
      cases s <;> simp_all [Shape.vertex, Vertex.Valid]
  · rintro ⟨s, notAnchor, hs⟩
    refine ⟨shapeImage N 0 P pDef s, ⟨s, ite_eq_right notAnchor⟩, ?_⟩
    rw [mem_shapeImage]
    cases s <;> simp_all [Shape.vertex, Vertex.Valid]

noncomputable def carrier (N h : V) (P : V → Prop) (pDef : ℒₛₑₜ-predicate P) : V :=
  outside (arity := arity) N P pDef ∪ shapeImage (arity := arity) N h P pDef .anchor

theorem mem_carrier (N h : V) (P : V → Prop) (pDef : ℒₛₑₜ-predicate P) (x : V) :
    x ∈ carrier (arity := arity) N h P pDef ↔
      ∃ v : Vertex V arity, v.Valid N h P ∧ x = encode N v := by
  rw [carrier, mem_union_iff, mem_outside N h, mem_shapeImage]
  constructor
  · rintro (⟨s, _, y, hy, hx⟩ | ⟨y, hy, hx⟩)
    · exact ⟨s.vertex y, hy, hx⟩
    · exact ⟨.anchor y, hy, hx⟩
  · rintro ⟨v, hv, hx⟩
    obtain ⟨s, y, rfl⟩ := Shape.covers v
    by_cases isAnchor : s = .anchor
    · subst s
      exact .inr ⟨y, hv, hx⟩
    · exact .inl ⟨s, isAnchor, y, hv, hx⟩

theorem valid_shape_definable (N h : V) {P : V → Prop} (pDef : ℒₛₑₜ-predicate P)
    (s : Shape arity) : ℒₛₑₜ-predicate (fun x : V => (s.vertex x).Valid N h P) := by
  cases s <;> dsimp [Shape.vertex, Vertex.Valid] <;> definability

theorem edge_shape_definable (h : V) (s t : Shape arity) :
    ℒₛₑₜ-relation (fun x y : V => Vertex.Edge h (s.vertex x) (t.vertex y)) := by
  have tupleDef (i : Fin arity) := tupleEntry_definable (V := V) i
  cases s <;> cases t <;>
    simp only [Shape.vertex, Vertex.Edge, Vertex.kind, Option.some.injEq,
      exists_eq_left']
  all_goals first | exact .const _ | unfold MarkerEdge; definability | unfold TopLt BlockLt; definability | definability

def RealizesEdge (N h : V) (P : V → Prop) (x y : V) : Prop :=
  ∃ s t : Shape arity, ∃ a b : V,
    (s.vertex a).Valid N h P ∧ (t.vertex b).Valid N h P ∧
    x = encode N (s.vertex a) ∧ y = encode N (t.vertex b) ∧
    Vertex.Edge h (s.vertex a) (t.vertex b)

theorem realizesEdge_definable (N h : V) {P : V → Prop} (pDef : ℒₛₑₜ-predicate P) :
    ℒₛₑₜ-relation (RealizesEdge (arity := arity) N h P) := by
  unfold RealizesEdge
  apply Language.Definable.fintype_exs
  intro s
  apply Language.Definable.fintype_exs
  intro t
  have sDef := valid_shape_definable N h pDef s
  have tDef := valid_shape_definable N h pDef t
  have eDef := edge_shape_definable h s t
  have fDef := encode_shape_definable N s
  have gDef := encode_shape_definable N t
  apply Language.Definable.exs
  apply Language.Definable.exs
  refine Language.Definable.and ?_ (Language.Definable.and ?_
    (Language.Definable.and ?_ (Language.Definable.and ?_ ?_)))
  · exact sDef.retraction (fun _ => 1)
  · exact tDef.retraction (fun _ => 0)
  · exact fDef.retraction ![2, 1]
  · exact gDef.retraction ![3, 0]
  · exact eDef.retraction ![1, 0]

theorem realizesEdge_iff {N h : V} {P : V → Prop} (transitive : IsTransitive N)
    {v w : Vertex V arity} (hv : v.Valid N h P) (hw : w.Valid N h P) :
    RealizesEdge (arity := arity) N h P (encode N v) (encode N w) ↔ Vertex.Edge h v w := by
  constructor
  · rintro ⟨s, t, a, b, ha, hb, sameV, sameW, edge⟩
    have eqV := encode_injective transitive hv ha sameV
    have eqW := encode_injective transitive hw hb sameW
    simpa only [eqV, eqW] using edge
  · intro edge
    obtain ⟨s, a, rfl⟩ := Shape.covers v
    obtain ⟨t, b, rfl⟩ := Shape.covers w
    exact ⟨s, t, a, b, hv, hw, rfl, rfl, edge⟩

noncomputable def edges (N h : V) (P : V → Prop) (pDef : ℒₛₑₜ-predicate P) : V :=
  let G := carrier (arity := arity) N h P pDef
  sep (G ×ˢ G) (fun p => RealizesEdge (arity := arity) N h P (kpair.π₁ p) (kpair.π₂ p))
    (by have defn := realizesEdge_definable (arity := arity) N h pDef; definability)

theorem edges_subset (N h : V) (P : V → Prop) (pDef : ℒₛₑₜ-predicate P) :
    edges (arity := arity) N h P pDef ⊆ carrier (arity := arity) N h P pDef ×ˢ carrier (arity := arity) N h P pDef := by
  intro p hp
  have separated : p ∈ carrier (arity := arity) N h P pDef ×ˢ
      carrier (arity := arity) N h P pDef ∧
      RealizesEdge (arity := arity) N h P (kpair.π₁ p) (kpair.π₂ p) := by
    simpa only [edges, mem_sep_iff] using hp
  exact separated.1

theorem edge_iff {N h : V} {P : V → Prop} (pDef : ℒₛₑₜ-predicate P)
    (transitive : IsTransitive N) {v w : Vertex V arity}
    (hv : v.Valid N h P) (hw : w.Valid N h P) :
    ⟨encode N v, encode N w⟩ₖ ∈ edges (arity := arity) N h P pDef ↔ Vertex.Edge h v w := by
  have vin : encode N v ∈ carrier (arity := arity) N h P pDef := (mem_carrier (arity := arity) N h P pDef _).mpr ⟨v, hv, rfl⟩
  have win : encode N w ∈ carrier (arity := arity) N h P pDef := (mem_carrier (arity := arity) N h P pDef _).mpr ⟨w, hw, rfl⟩
  simp only [edges, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair, vin, win,
    true_and, realizesEdge_iff transitive hv hw]

theorem edges_loopless {N h : V} {P : V → Prop} (pDef : ℒₛₑₜ-predicate P)
    (transitive : IsTransitive N) (x : V) : ⟨x,x⟩ₖ ∉ edges (arity := arity) N h P pDef := by
  intro loop
  have hx := (kpair_mem_iff.mp (edges_subset N h P pDef _ loop)).1
  obtain ⟨v, hv, rfl⟩ := (mem_carrier (arity := arity) N h P pDef x).mp hx
  exact Vertex.edge_loopless h v ((edge_iff pDef transitive hv hv).mp loop)

theorem edges_outgoing {n : Nat} {N h : V} {P : V → Prop} (pDef : ℒₛₑₜ-predicate P)
    (transitive : IsTransitive N) {x : V} (hx : x ∈ carrier (arity := n + 1) N h P pDef) :
    ∃ y ∈ carrier (arity := n + 1) N h P pDef, ⟨x,y⟩ₖ ∈ edges (arity := n + 1) N h P pDef := by
  obtain ⟨v, hv, rfl⟩ := (mem_carrier (arity := n + 1) N h P pDef x).mp hx
  obtain ⟨w, hw, edge⟩ := v.outgoing N h P hv
  exact ⟨encode N w, (mem_carrier (arity := n + 1) N h P pDef _).mpr ⟨w, hw, rfl⟩,
    (edge_iff pDef transitive hv hw).mpr edge⟩

end IncidenceSet
end OpenTuring.SetTheory.Graph
