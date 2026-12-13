module
public import OpenTuring.Theory.I0.ClassMap
public import OpenTuring.SetTheory.Rank.FoundationLimitClosure

/-! The lower restriction and its image belong to the fixed carrier at a
successor-closed height. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Rank (cumulativeLevel)

open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Rank

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

attribute [local irreducible] MapAt

theorem Witness.seed_mem_carrier {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    (closed : ∀ α < w.heightOrdinal.toOrdinal, α.succ < w.heightOrdinal.toOrdinal) :
    graph ∈ X := by
  rw [w.carrier]
  change graph ∈ cumulativeLevel w.heightOrdinal.toOrdinal.succ.val
  rw [OpenTuring.SetTheory.Rank.level_succ]
  apply mem_power_iff.mpr
  intro p inGraph
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function w.restriction.1 p inGraph)
  exact kpair_mem_level closed (w.lowerLevel ▸ hx) (w.lowerLevel ▸ hy)

theorem Witness.seed_image_mem_carrier {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    (closed : ∀ α < w.heightOrdinal.toOrdinal, α.succ < w.heightOrdinal.toOrdinal) :
    ∃ seed ∈ X, RelativeConstructible X seed ∧ MapAt X U graph seed := by
  let S : ConstructiblePoint X := ⟨graph, w.proper⟩
  let C : ConstructiblePoint X := ⟨X, base_in_class X⟩
  have fixed : w.classMap C = C := Subtype.ext (w.classMap_value C w.fixesCarrier)
  have law := w.classMap_elementary “x y. x ∈ y” ![S, C]
  change graph ∈ X ↔ (w.classMap S).val ∈ (w.classMap C).val at law
  rw [fixed] at law
  exact ⟨(w.classMap S).val, law.mp (w.seed_mem_carrier closed), (w.classMap S).property, w.classMap_at S⟩

end OpenTuring.Theory.I0
