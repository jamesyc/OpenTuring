module
public import OpenTuring.SetTheory.Graphs.BoundedRelation

/-! Reversal of an internal relation graph.  Only ordered-pair members
are retained; involution is stated for actual function graphs. -/
@[expose] public section

namespace OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

def reverseGraphDef : SetTheorySemisentence 2 :=
  f“out graph. ∀ p, p ∈ out ↔ ∃ x y, p = !kpair.dfn y x ∧ !kpair.dfn x y ∈ graph”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

noncomputable def reverseGraph (graph : V) : V :=
  boundedRelationGraph (range graph) (domain graph) (fun x y => (⟨y, x⟩ₖ : V) ∈ graph) (by definability)

theorem mem_reverseGraph (graph p : V) : p ∈ reverseGraph graph ↔
    ∃ x y, p = (⟨y, x⟩ₖ : V) ∧ (⟨x, y⟩ₖ : V) ∈ graph := by
  rw [reverseGraph, mem_boundedRelationGraph]
  constructor
  · rintro ⟨_, y, x, shape, entry⟩
    exact ⟨x, y, shape, entry⟩
  · rintro ⟨x, y, rfl, entry⟩
    exact ⟨mem_prod_iff.mpr ⟨y, mem_range_of_kpair_mem entry, x, mem_domain_of_kpair_mem entry, rfl⟩,
      y, x, rfl, entry⟩

@[simp] theorem reverseGraph_entry {graph x y : V} :
    (⟨x, y⟩ₖ : V) ∈ reverseGraph graph ↔ (⟨y, x⟩ₖ : V) ∈ graph := by
  simp only [mem_reverseGraph, kpair_iff]
  constructor
  · rintro ⟨a, b, ⟨rfl, rfl⟩, entry⟩
    exact entry
  · exact fun entry => ⟨y, x, ⟨rfl, rfl⟩, entry⟩

theorem reverseGraph_defines : ℒₛₑₜ-function₁[V] (reverseGraph : V → V) via reverseGraphDef :=
  .mk fun v => by
    simp [reverseGraphDef, kpair.defined.iff, mem_ext_iff (y := reverseGraph (v 1)), mem_reverseGraph]

theorem reverseGraph_defined : ℒₛₑₜ-function₁[V] (reverseGraph : V → V) := reverseGraph_defines.to_definable

theorem reverseGraph_mono {first second : V} (included : first ⊆ second) :
    reverseGraph first ⊆ reverseGraph second := by
  intro p member
  obtain ⟨x, y, shape, edge⟩ := (mem_reverseGraph first p).mp member
  exact (mem_reverseGraph second p).mpr ⟨x, y, shape, included _ edge⟩

@[simp] theorem domain_reverseGraph (graph : V) : domain (reverseGraph graph) = range graph := by
  apply mem_ext_iff.mpr
  exact fun x => by simp only [mem_domain_iff, mem_range_iff, reverseGraph_entry]

@[simp] theorem range_reverseGraph (graph : V) : range (reverseGraph graph) = domain graph := by
  apply mem_ext_iff.mpr
  exact fun x => by simp only [mem_domain_iff, mem_range_iff, reverseGraph_entry]

theorem reverseGraph_function {graph : V} (injection : Injective graph) :
    reverseGraph graph ∈ domain graph ^ range graph := by
  apply mem_function.intro
  · exact fun _ member => (mem_boundedRelationGraph.mp member).1
  · intro x member
    obtain ⟨y, entry⟩ := mem_range_iff.mp member
    exact ⟨y, reverseGraph_entry.mpr entry,
      fun z other => injection z y x (reverseGraph_entry.mp other) entry⟩

theorem reverseGraph_injective {graph : V} (function : IsFunction graph) : Injective (reverseGraph graph) := by
  let _ := function
  exact fun _ _ _ one two => IsFunction.unique (reverseGraph_entry.mp one) (reverseGraph_entry.mp two)

theorem reverseGraph_involution {graph : V} (function : IsFunction graph) : reverseGraph (reverseGraph graph) = graph := by
  let _ := function
  apply mem_ext_iff.mpr
  intro p
  constructor
  · rintro member
    obtain ⟨x, y, rfl, edge⟩ := (mem_reverseGraph _ _).mp member
    exact reverseGraph_entry.mp edge
  · intro member
    obtain ⟨x, y, rfl⟩ := IsFunction.mem_eq_kpair member
    exact reverseGraph_entry.mpr (reverseGraph_entry.mpr member)

theorem injective_insert {graph x y : V} (injection : Injective graph) (fresh : y ∉ range graph) :
    Injective (insert (⟨x, y⟩ₖ : V) graph) := by
  intro a b z one two
  rcases mem_insert.mp one with same | old
  · obtain ⟨rfl, rfl⟩ := kpair_inj same
    rcases mem_insert.mp two with same | old
    · exact (kpair_inj same).1.symm
    · exact (fresh (mem_range_of_kpair_mem old)).elim
  · rcases mem_insert.mp two with same | other
    · obtain ⟨rfl, rfl⟩ := kpair_inj same
      exact (fresh (mem_range_of_kpair_mem old)).elim
    · exact injection a b z old other

end OpenTuring.SetTheory.Graphs
