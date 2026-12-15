module
public import OpenTuring.SetTheory.Graphs.FiniteTupleSurjection
public import OpenTuring.SetTheory.Graphs.ReverseGraph

/-! First-order graphs acting on entire internal tuples.  Inversion,
composition, and uniqueness use the represented coordinate graph. -/
@[expose] public section

namespace OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords

def mapsTupleDef : SetTheorySemisentence 3 :=
  f“graph source target. !seq.dfn source ∧ !seq.dfn target ∧ !lh.dfn source = !lh.dfn target ∧
    ∀ i ∈ !lh.dfn source, !kpair.dfn (!znth.dfn source i) (!znth.dfn target i) ∈ graph”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def MapsTuple (graph source target : V) : Prop :=
  Seq source ∧ Seq target ∧ lh source = lh target ∧
    ∀ i ∈ lh source, (⟨znth source i, znth target i⟩ₖ : V) ∈ graph

theorem mapsTuple_defines : ℒₛₑₜ-relation₃[V] (MapsTuple : V → V → V → Prop) via mapsTupleDef :=
  .mk fun v => by
    simp [mapsTupleDef, seq.defined.iff, lh.defined.iff, znth.defined.iff, kpair.defined.iff, MapsTuple]

theorem mapsTuple_defined : ℒₛₑₜ-relation₃[V] (MapsTuple : V → V → V → Prop) := mapsTuple_defines.to_definable

namespace MapsTuple

theorem source_subset {graph source target : V} (maps : MapsTuple graph source target) :
    range source ⊆ domain graph := by
  intro x member
  obtain ⟨i, entry⟩ := mem_range_iff.mp member
  have edge := maps.2.2.2 i (maps.1.lt_lh_of_mem entry)
  rw [maps.1.znth_eq_of_mem entry] at edge
  exact mem_domain_of_kpair_mem edge

theorem target_subset {graph source target : V} (maps : MapsTuple graph source target) :
    range target ⊆ range graph := by
  intro y member
  obtain ⟨i, entry⟩ := mem_range_iff.mp member
  have edge := maps.2.2.2 i (maps.2.2.1.symm ▸ maps.2.1.lt_lh_of_mem entry)
  rw [maps.2.1.znth_eq_of_mem entry] at edge
  exact mem_range_of_kpair_mem edge

theorem identity {S tuple : V} (seq : Seq tuple) (contained : range tuple ⊆ S) :
    MapsTuple (SetTheory.identity S) tuple tuple :=
  ⟨seq, seq, rfl, fun i member => kpair_mem_identity_iff.mpr
    ⟨contained _ (mem_range_of_kpair_mem (seq.znth member)), rfl⟩⟩

theorem reverse {graph source target : V} (maps : MapsTuple graph source target) :
    MapsTuple (reverseGraph graph) target source :=
  ⟨maps.2.1, maps.1, maps.2.2.1.symm, fun i member =>
    reverseGraph_entry.mpr (maps.2.2.2 i (maps.2.2.1.symm ▸ member))⟩

theorem compose {first second source middle target : V}
    (one : MapsTuple first source middle) (two : MapsTuple second middle target) :
    MapsTuple (SetTheory.compose first second) source target :=
  ⟨one.1, two.2.1, one.2.2.1.trans two.2.2.1, fun i member =>
    kpair_mem_compose_iff.mpr ⟨znth middle i, one.2.2.2 i member,
      two.2.2.2 i (one.2.2.1 ▸ member)⟩⟩

theorem unique {graph source first second : V} (function : IsFunction graph)
    (one : MapsTuple graph source first) (two : MapsTuple graph source second) : first = second := by
  let _ := function
  apply one.2.1.lh_ext two.2.1 (one.2.2.1.symm.trans two.2.2.1)
  intro i x y ix iy
  have available : i ∈ lh source := one.2.2.1.symm ▸ one.2.1.lt_lh_of_mem ix
  rw [← one.2.1.znth_eq_of_mem ix, ← two.2.1.znth_eq_of_mem iy]
  exact IsFunction.unique (one.2.2.2 i available) (two.2.2.2 i available)

theorem mono {first second source target : V} (maps : MapsTuple first source target) (included : first ⊆ second) :
    MapsTuple second source target :=
  ⟨maps.1, maps.2.1, maps.2.2.1, fun i member => included _ (maps.2.2.2 i member)⟩

theorem map {graph A B tuple : V} (function : graph ∈ B ^ A) (formed : tuple ∈ tupleUniverse A) :
    MapsTuple graph tuple (tupleMap graph tuple) := by
  obtain ⟨_, seq, length, reads⟩ := tupleMap_spec function formed
  exact ⟨((mem_tupleUniverse _ _).mp formed).1, seq, length.symm, reads⟩

theorem eq_tupleMap {graph A B source target : V} (function : graph ∈ B ^ A)
    (formed : source ∈ tupleUniverse A) (maps : MapsTuple graph source target) :
    target = tupleMap graph source := maps.unique (IsFunction.of_mem function) (map function formed)

end MapsTuple
end OpenTuring.SetTheory.Graphs
