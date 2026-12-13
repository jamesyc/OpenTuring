module
public import OpenTuring.SetTheory.Choice.OrdinalSelector
public import OpenTuring.SetTheory.Choice.OrdinalCover

/-! Label the moves of a serial relation by a fixed carrier and a least ordinal. -/
public section
namespace OpenTuring.SetTheory.Choice
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- If ordinal-indexed copies of C enumerate Y, each move of a serial
relation on Y can be selected using just one parameter in C. At a fixed
parameter use the least ordinal index giving a legal successor. -/
theorem OrdinalCover.serial_labels_from {A C Y r : V} (cover : OrdinalCover C Y) {a : V} (seed : a ∈ Y)
    (serial : ∀ x ∈ A, ∃ y ∈ Y, (⟨x, y⟩ₖ : V) ∈ r) :
    ∃ g ∈ Y ^ (A ×ˢ C),
      ∀ x ∈ A, ∃ c ∈ C, value g (⟨x, c⟩ₖ : V) ∈ Y ∧
        (⟨x, value g (⟨x, c⟩ₖ : V)⟩ₖ : V) ∈ r := by
  obtain ⟨α, q, fn, onto⟩ := cover
  letI := IsFunction.of_mem fn
  let P (t i : V) := i ∈ (α : V) ∧
    (⟨kpair.π₁ t, value q (⟨kpair.π₂ t, i⟩ₖ : V)⟩ₖ : V) ∈ r
  have defined : ℒₛₑₜ-relation[V] P := by unfold P; definability
  obtain ⟨index, idxDef, selects⟩ := definable_ordinal_selector P defined
  classical
  let raw (t : V) := value q (⟨kpair.π₂ t, index t⟩ₖ : V)
  have rawDef : ℒₛₑₜ-function₁[V] raw := by unfold raw; definability
  let read (t : V) := if raw t ∈ Y then raw t else a
  have readDef : ℒₛₑₜ-function₁[V] read := by
    let R (y t : V) := (raw t ∈ Y ∧ y = raw t) ∨ (raw t ∉ Y ∧ y = a)
    have d : ℒₛₑₜ-relation[V] R := by unfold R; definability
    exact d.of_iff fun v => by by_cases h : raw (v 1) ∈ Y <;> simp [read,R,h]
  let g := functionGraphOver (A ×ˢ C) read readDef
  have graph : g ∈ Y ^ (A ×ˢ C) := by
    apply functionGraphOver_function
    intro t _
    by_cases h : raw t ∈ Y <;> simp [read,h,seed]
  letI := IsFunction.of_mem graph
  refine ⟨g, graph, fun x hx => ?_⟩
  obtain ⟨y, hy, edge⟩ := serial x hx
  obtain ⟨z, entry⟩ := mem_range_iff.mp (onto.symm ▸ hy)
  obtain ⟨c, hc, i, hi, rfl⟩ := mem_prod_iff.mp (mem_of_mem_functions fn entry).1
  let t : V := ⟨x, c⟩ₖ
  have witness : P t i := by
    simpa only [t, P, kpair.π₁_kpair, kpair.π₂_kpair, value_of_entry entry] using And.intro hi edge
  have ord := α.ordinal.of_mem hi
  have chosen := ((selects t).resolve_right fun h => h.1 ⟨i, ord, witness⟩).2.1
  have bounds : index t ∈ (α : V) := chosen.1
  obtain ⟨y', hy', hit⟩ := exists_of_mem_function fn (⟨c, index t⟩ₖ : V)
    (mem_prod_iff.mpr ⟨c, hc, index t, bounds, rfl⟩)
  have atT : value g t = read t := value_of_entry ((functionGraphOver_apply _ _ _ t _).mpr
    ⟨mem_prod_iff.mpr ⟨x, hx, c, hc, rfl⟩, rfl⟩)
  have inside : raw t ∈ Y := by
    change value q (⟨kpair.π₂ t, index t⟩ₖ : V) ∈ Y
    rw [show kpair.π₂ t = c from kpair.π₂_kpair x c, value_of_entry hit]
    exact hy'
  have computed : value g t = raw t := atT.trans (by simp [read,inside])
  refine ⟨c, hc, computed.symm ▸ inside, ?_⟩
  change (⟨x, value g t⟩ₖ : V) ∈ r
  rw [computed]
  simpa only [t, kpair.π₁_kpair, raw] using chosen.2

theorem OrdinalCover.serial_labels {C Y r : V} (cover : OrdinalCover C Y) {a : V} (seed : a ∈ Y)
    (serial : ∀ x ∈ Y, ∃ y ∈ Y, (⟨x, y⟩ₖ : V) ∈ r) :
    ∃ g ∈ Y ^ (Y ×ˢ C),
      ∀ x ∈ Y, ∃ c ∈ C, value g (⟨x, c⟩ₖ : V) ∈ Y ∧
        (⟨x, value g (⟨x, c⟩ₖ : V)⟩ₖ : V) ∈ r :=
  cover.serial_labels_from seed serial

end OpenTuring.SetTheory.Choice
