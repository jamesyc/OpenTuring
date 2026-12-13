module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.SetTheory.Graphs.ModelEnvelope
public import OpenTuring.SetTheory.Hulls.RankBounds

open OpenTuring.Logic.Membership
@[expose] public section

open OpenTuring.SetTheory.Graphs (pair_components_in)

namespace OpenTuring.SetTheory

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.FirstOrder
open Hulls

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "memRel" => (fun x y : V => x ∈ y)

noncomputable def hierarchyGraph (bound : V) : V :=
  repl (fun index => ⟨index,hierarchy index⟩ₖ) (by definability) bound

theorem hierarchyGraph_entry (bound index value : V) :
    ⟨index,value⟩ₖ ∈ hierarchyGraph bound ↔ index ∈ bound ∧ value = hierarchy index := by
  rw [hierarchyGraph, repl_spec]
  constructor
  · rintro ⟨i, hi, pair⟩
    obtain ⟨rfl,rfl⟩ := kpair_inj pair
    exact ⟨hi, rfl⟩
  · rintro ⟨inside,rfl⟩
    exact ⟨index,inside,rfl⟩

theorem hierarchyGraph_values_in {D bound i : V} (transitive : IsTransitive D)
    (graphIn : hierarchyGraph bound ∈ D) (level : i ∈ bound) :
    i ∈ D ∧ hierarchy i ∈ D :=
  pair_components_in transitive (transitive.transitive _ graphIn _
    ((hierarchyGraph_entry bound i _).mpr ⟨level,rfl⟩))

namespace CodedSelfEmbedding

variable {D w j : V} (emb : CodedSelfEmbedding w D j) (transitive : IsTransitive D)
include emb transitive

theorem fixes_hierarchy_level {bound i : V} (graphIn : hierarchyGraph bound ∈ D)
    (graphFixed : OpenTuring.SetTheory.Arithmetic.At memRel j (hierarchyGraph bound) (hierarchyGraph bound))
    (level : i ∈ bound) (fixed : OpenTuring.SetTheory.Arithmetic.At memRel j i i) :
    OpenTuring.SetTheory.Arithmetic.At memRel j (hierarchy i) (hierarchy i) := by
  have entry := (hierarchyGraph_entry bound i _).mpr ⟨level,rfl⟩
  obtain ⟨iIn,hIn⟩ := hierarchyGraph_values_in transitive graphIn level
  let a : {x : V // x ∈ D} := ⟨i,iIn⟩
  let b : {x : V // x ∈ D} := ⟨hierarchy i,hIn⟩
  let p : {x : V // x ∈ D} := ⟨⟨i,hierarchy i⟩ₖ,transitive.transitive _ graphIn _ entry⟩
  let f : {x : V // x ∈ D} := ⟨hierarchyGraph bound,graphIn⟩
  have transported := (emb.preserves_mem p f).mp entry
  rw [(emb.preserves_kpair transitive a b p).mp rfl,
    (emb.image_eq_iff a i).mpr fixed, (emb.image_eq_iff f _).mpr graphFixed] at transported
  exact (emb.image_eq_iff b _).mp ((hierarchyGraph_entry bound i _).mp transported).2

theorem fixes_below_hierarchy {bound : V} (ordinal : IsOrdinal bound)
    (graphIn : hierarchyGraph bound ∈ D)
    (graphFixed : OpenTuring.SetTheory.Arithmetic.At memRel j (hierarchyGraph bound) (hierarchyGraph bound))
    (ordinals : ∀ i ∈ bound, OpenTuring.SetTheory.Arithmetic.At memRel j i i) :
    ∀ i ∈ bound, ∀ x ∈ hierarchy i, OpenTuring.SetTheory.Arithmetic.At memRel j x x := by
  letI := ordinal
  let P (i : V) : Prop := i ∈ bound → ∀ x ∈ hierarchy i, ⟨x,x⟩ₖ ∈ j
  have definable : ℒₛₑₜ-predicate P := by unfold P; definability
  have induction : ∀ i : Ordinal V, P i := by
    apply transfinite_induction P definable
    intro i previous within x belongs
    obtain ⟨k,earlier,subset⟩ := (mem_hierarchy_iff i x).mp belongs
    have kBelow := ordinal.transitive i.val within k earlier
    have kOrdinal := IsOrdinal.of_mem earlier
    have fixedLevel := emb.fixes_hierarchy_level transitive graphIn graphFixed kBelow (ordinals k kBelow)
    have levelIn := (hierarchyGraph_values_in transitive graphIn kBelow).2
    have xIn := transitive.transitive _ (hierarchyGraph_values_in transitive graphIn within).2 x belongs
    let a : {z : V // z ∈ D} := ⟨x,xIn⟩
    let b : {z : V // z ∈ D} := ⟨hierarchy k,levelIn⟩
    have after := (emb.preserves_subset transitive a b).mp subset
    rw [(emb.image_eq_iff b _).mpr fixedLevel] at after
    have members (z : V) (hz : z ∈ hierarchy k) : z ∈ x ↔ z ∈ (emb.image a).val := by
      let point : {u : V // u ∈ D} := ⟨z,transitive.transitive _ levelIn z hz⟩
      have atZ := (Arithmetic.at_iff j z z).mpr
        (previous kOrdinal.toOrdinal earlier kBelow z hz)
      have relation := emb.preserves_mem point a
      rw [(emb.image_eq_iff point z).mpr atZ] at relation
      exact relation
    apply (Arithmetic.at_iff j x x).mp
    apply (emb.image_eq_iff a x).mp
    apply mem_ext
    intro z
    exact ⟨fun hz => (members z (after z hz)).mpr hz,
      fun hz => (members z (subset z hz)).mp hz⟩
  intro i earlier x belongs
  let oi := (IsOrdinal.of_mem earlier).toOrdinal
  exact (Arithmetic.at_iff j x x).mpr (induction oi earlier x belongs)

end CodedSelfEmbedding
end OpenTuring.SetTheory
