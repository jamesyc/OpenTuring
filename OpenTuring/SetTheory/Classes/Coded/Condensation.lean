module
public import OpenTuring.SetTheory.Classes.Coded.CondensationStages

/-! Condensation of the actual small hierarchy/satisfaction hull. The
height is a represented image set of the hull's internal ordinals. -/
@[expose] public section

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Collapse OpenTuring.SetTheory.Order
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

namespace CondensationHull

noncomputable def ordinalImage (hull graph : V) : V :=
  repl (value graph) (by definability) (sep hull IsOrdinal (by definability))

theorem mem_ordinalImage (hull graph y : V) :
    y ∈ ordinalImage hull graph ↔ ∃ a ∈ hull, IsOrdinal a ∧ y = value graph a := by
  rw [ordinalImage, repl_spec]
  constructor
  · rintro ⟨a, member, same⟩
    obtain ⟨aIn, ordinal⟩ := mem_sep_iff.mp member
    exact ⟨a, aIn, ordinal, same⟩
  · rintro ⟨a, aIn, ordinal, same⟩
    exact ⟨a, mem_sep_iff.mpr ⟨aIn, ordinal⟩, same⟩

theorem ordinalImage_defined : ℒₛₑₜ-function₂[V] (ordinalImage : V → V → V) := by
  let specification (out hull graph : V) :=
    ∀ y, y ∈ out ↔ ∃ a ∈ hull, IsOrdinal a ∧ y = value graph a
  have defined : ℒₛₑₜ-relation₃[V] specification := by unfold specification; definability
  exact defined.of_iff fun v => by
    change v 0 = ordinalImage (v 1) (v 2) ↔ _
    rw [mem_ext_iff]
    simp only [mem_ordinalImage, specification]

variable {hull target graph : V} (closed : CondensationHull hull)
variable (collapse : MostowskiCollapse hull (fun a b : V => a ∈ b) target graph)

include collapse

theorem ordinalImage_ordinal : IsOrdinal (ordinalImage hull graph) := by
  apply IsOrdinal.of_transitive_of_isOrdinal
  · constructor
    intro y yIn z zIn
    obtain ⟨a, aIn, ordinal, rfl⟩ := (mem_ordinalImage hull graph y).mp yIn
    obtain ⟨b, bIn, before, rfl⟩ := (collapse.value_members aIn z).mp zIn
    exact (mem_ordinalImage hull graph _).mpr ⟨b, bIn, ordinal.of_mem before, rfl⟩
  · intro y yIn
    obtain ⟨a, aIn, ordinal, rfl⟩ := (mem_ordinalImage hull graph y).mp yIn
    exact collapse.ordinal_value aIn ordinal

include closed

theorem ordinalImage_nonzero : ordinalImage hull graph ≠ ∅ := by
  have member : (∅ : V) ∈ ordinalImage hull graph := (mem_ordinalImage hull graph ∅).mpr
    ⟨∅, closed.empty, inferInstance, (collapse.empty_value closed.empty).symm⟩
  exact fun same => not_mem_empty (same ▸ member)

theorem ordinalImage_limit : ordinalImage hull graph ≠ SetTheory.succ (⋃ˢ (ordinalImage hull graph)) := by
  apply not_successor_of_closed
  intro y yIn
  obtain ⟨a, aIn, ordinal, rfl⟩ := (mem_ordinalImage hull graph y).mp yIn
  let _ := ordinal
  exact (mem_ordinalImage hull graph _).mpr
    ⟨SetTheory.succ a, closed.successor aIn, inferInstance,
      (collapse.successor_value aIn (closed.successor aIn)).symm⟩

/-- No external well-foundedness is used: stage identification was
proved by the ambient model's definable ordinal induction. -/
theorem collapse_eq_stage (constructible : ∀ x : V, RelativeConstructible ∅ x) :
    target = relativeConstructibleStage (∅ : V) (ordinalImage hull graph) := by
  let height := (ordinalImage_ordinal collapse).toOrdinal
  have nonzero := closed.ordinalImage_nonzero collapse
  have limit := closed.ordinalImage_limit collapse
  let _ := IsFunction.of_mem collapse.function
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro present
    obtain ⟨x, edge⟩ := mem_range_iff.mp (collapse.onto.symm ▸ present)
    have xIn := (mem_of_mem_functions collapse.function edge).1
    obtain ⟨a, aIn, ordinal, earlier⟩ := closed.appearance constructible xIn
    have mapped := (collapse.reflects x (relativeConstructibleStage (∅ : V) a) z
      (value graph (relativeConstructibleStage (∅ : V) a)) edge
      (collapse.value_entry (closed.stage aIn))).2.mp earlier
    have stage := closed.stage_image collapse ordinal.toOrdinal aIn
    change value graph (relativeConstructibleStage (∅ : V) a) =
      relativeConstructibleStage (∅ : V) (value graph a) at stage
    rw [stage] at mapped
    exact (mem_stage_limit (∅ : V) height nonzero limit z).mpr
      ⟨value graph a, (mem_ordinalImage hull graph _).mpr ⟨a, aIn, ordinal, rfl⟩, mapped⟩
  · intro present
    obtain ⟨b, bIn, earlier⟩ := (mem_stage_limit (∅ : V) height nonzero limit z).mp present
    obtain ⟨a, aIn, ordinal, rfl⟩ := (mem_ordinalImage hull graph b).mp bIn
    have stage := closed.stage_image collapse ordinal.toOrdinal aIn
    change value graph (relativeConstructibleStage (∅ : V) a) =
      relativeConstructibleStage (∅ : V) (value graph a) at stage
    rw [← stage] at earlier
    exact collapse.transitive.transitive _ (collapse.value_inside (closed.stage aIn)) z earlier

omit closed collapse in
theorem ordinalImage_cardLE (order : DefinableGlobalWellOrder V) (hull graph : V) :
    ordinalImage hull graph ≤# hull :=
  (order.repl_cardLE (value graph) (by definability) _).trans
    (cardLE_of_subset (fun _ member => (mem_sep_iff.mp member).1))

end CondensationHull

/-- A small seed has a small represented hull whose actual membership
collapse is a constructible level. The premise `constructible` is
supplied by the library's proved `V=L` theorem for its constructible host. -/
theorem constructible_small_collapse (order : DefinableGlobalWellOrder V)
    (constructible : ∀ x : V, RelativeConstructible ∅ x) {seed k : V}
    (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k) (seedBound : seed ≤# k) :
    ∃ hull, ∃ height : Ordinal V, ∃ graph, seed ⊆ hull ∧ hull ≤# k ∧ (height : V) ≤# k ∧
      MostowskiCollapse hull (fun a b : V => a ∈ b)
        (relativeConstructibleStage (∅ : V) (height : V)) graph := by
  obtain ⟨hull, contains, small, closed⟩ := condensation_hull_exists order ordinal infinite seedBound
  obtain ⟨target, graph, collapse⟩ := closed.collapse_exists
  let height := (CondensationHull.ordinalImage_ordinal collapse).toOrdinal
  have same := closed.collapse_eq_stage collapse constructible
  refine ⟨hull, height, graph, contains, small,
    (CondensationHull.ordinalImage_cardLE order hull graph).trans small, ?_⟩
  exact same ▸ collapse

end OpenTuring.SetTheory.Classes
