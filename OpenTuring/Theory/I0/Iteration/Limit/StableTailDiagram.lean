module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Hulls.TailRuns
public import OpenTuring.Theory.I0.Iteration.Limit.TailOrdinalSupport

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem relativeConstructibleStage)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf TransitiveClass)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)

open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem Witness.restriction_of_inner_reads {height κ W X U graph : V}
    (state : Witness height κ W X U graph) [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (H g : ConstructiblePoint X) (fn : g ∈ H ^ H)
    (atMap : ∀ a ∈ H, ∀ b : ConstructiblePoint X, (⟨a,b⟩ₖ : ConstructiblePoint X) ∈ g ↔ MapAt X U a.val b.val) :
    Restricts X U H.val H.val g.val := by
  let Point := ConstructiblePoint X
  refine ⟨(class_function_iff g H H).mp fn, fun x hx y => ?_⟩
  let u : Point := ⟨x, class_mem H.property hx⟩
  constructor
  · intro atY
    let v : Point := ⟨y, graph_value_in_class g atY⟩
    have inGraph := (class_at_iff g u v).mpr atY
    exact (atMap u hx v).mp ((at_iff_mem_kpair _ _ _).mp inGraph)
  · intro mapped
    let v := state.classMap u
    have vVal : v.val = y := state.classMap_value u y mapped
    have inGraph := (atMap u hx v).mpr (state.classMap_at u)
    exact vVal ▸ (class_at_iff g u v).mp ((at_iff_mem_kpair _ _ _).mpr inGraph)

/-- The canonically computed hull maps agree with the actual class maps
from some internal natural onward, for any finite ordinal support. -/
theorem Witness.ordinal_hull_diagram_eventually_exact {height κ W X U graph history square : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (start : znth history 0 = (⟨U, graph⟩ₖ : V))
    (each : ∀ n ∈ (ω : V), IterationState height W X (znth history n) ∧ Advances X (znth history n) (znth history (SetTheory.succ n))) :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let C := basePoint X
    ∀ index p maps : Point, IsOrdinal index → Seq p → lh p ∈ (ω : Point) → (∀ i ∈ lh p, IsOrdinal (znth p i)) →
      let S := relativeConstructibleStage C index
      let H := definableHull (insert p (insert C C)) S
      CanonicalHullDiagram (⋃ˢ C) C S p (⟨graph,w.proper⟩ : Point) maps →
      ∃ c ∈ (ω : V), ∀ n ∈ (ω : V), c ⊆ n →
        Restricts X (kpair.π₁ (znth history n)) H.val H.val (znth maps.val n) := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  dsimp only
  intro index p maps ordinal seq finite ordinals given
  let S := relativeConstructibleStage C index
  let H := definableHull (insert p (insert C C)) S
  let α := ((TransitiveClass.ordinal_iff index).mp ordinal).toOrdinal
  obtain ⟨a, ha, fixesA⟩ := w.iteration_ordinals_eventually_fixed closed clock pairs onto start each α
  obtain ⟨b, hb, fixesP⟩ := w.ordinal_support_eventually_fixed closed clock pairs onto start each p seq finite ordinals
  obtain ⟨c, hc, aBefore, bBefore⟩ := common_time (ω_succ_closed ha) hb
  obtain ⟨canonical, definition, reads⟩ := w.constructible_hull_diagram_reads closed start each index p
  have same : canonical = maps := canonical_hull_diagram_unique definition given
  refine ⟨c, hc, fun n hn after => ?_⟩
  have nat : n ∈ (ω : Point).val := ((TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem)).symm ▸ hn
  let t : Point := ⟨n, class_mem (ω : Point).property nat⟩
  have stageFixed := fixesA n hn (subset_trans aBefore after _ (mem_succ_self a))
  have supportFixed := fixesP n hn (subset_trans bBefore after)
  obtain ⟨fn, atMap⟩ := reads t nat stageFixed supportFixed
  let g := znth canonical t
  have gVal : g.val = znth maps.val n := (class_znth_val canonical t).trans (congrArg (fun f : Point => znth f.val n) same)
  rw [← gVal]
  obtain ⟨_, state⟩ := (each n hn).1.2
  exact state.restriction_of_inner_reads H g fn atMap

end OpenTuring.Theory.I0.Iteration
