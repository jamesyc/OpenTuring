module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Limit.CarrierLimitDiagram
public import OpenTuring.Theory.I0.Iteration.Hulls.HullDiagram

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible relativeConstructibleStage)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf TransitiveClass)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)

open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem Witness.classMap_fixes_naturals {height κ W X U graph : V}
    (w : Witness height κ W X U graph) [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (i : ConstructiblePoint X) (hi : i ∈ (ω : ConstructiblePoint X)) : w.classMap i = i := by
  have finite : i.val ∈ (ω : V) := (TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show i.val ∈ (ω : ConstructiblePoint X).val from hi)
  have lower : Ordinal.ω (V := V) ≤ w.criticalOrdinal.toOrdinal := le_of_not_gt w.critical_not_natural
  exact Subtype.ext (w.classMap_value i i.val (w.fixesBelow _ (lower _ finite)))

/-- The sequence computed from the first lower graph reads the exact
finite iterate at each time when its index and parameter are fixed. -/
theorem Witness.constructible_hull_diagram_reads {height κ W X U graph history : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (start : znth history 0 = (⟨U, graph⟩ₖ : V))
    (each : ∀ n ∈ (ω : V), IterationState height W X (znth history n) ∧
      Advances X (znth history n) (znth history (SetTheory.succ n))) :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let C := basePoint X
    ∀ index p : Point,
      let s := relativeConstructibleStage C index
      let H := definableHull (insert p (insert C C)) s
      ∃ maps : Point, CanonicalHullDiagram (⋃ˢ C) C s p (⟨graph, w.proper⟩ : Point) maps ∧
        ∀ n ∈ (ω : Point), MapAt X (kpair.π₁ (znth history n.val)) index.val index.val →
          MapAt X (kpair.π₁ (znth history n.val)) p.val p.val →
          znth maps n ∈ H ^ H ∧ ∀ a ∈ H, ∀ b : Point,
            (⟨a,b⟩ₖ : Point) ∈ znth maps n ↔ MapAt X (kpair.π₁ (znth history n.val)) a.val b.val := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  dsimp only
  intro index p
  let s := relativeConstructibleStage C index
  let H := definableHull (insert p (insert C C)) s
  obtain ⟨carrier, canonical, system, restrictions⟩ := w.constructible_carrier_diagram closed start each
  obtain ⟨maps, diagram, expands⟩ := expand_carrier_diagram (S := s) (p := p) canonical
  refine ⟨maps, diagram, fun n hn stageFixed paramFixed => ?_⟩
  have ambient : n.val ∈ (ω : V) := (TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show n.val ∈ (ω : Point).val from hn)
  obtain ⟨_, _, state⟩ := (each n.val ambient).1
  let j := state.classMap
  have fixedIndex : j index = index := Subtype.ext (state.classMap_value index index.val stageFixed)
  have fixedS : j s = s := fixes_constructible_stage state.classMap_elementary state.classMap_carrier fixedIndex
  have fixedP : j p = p := Subtype.ext (state.classMap_value p p.val paramFixed)
  let g := znth carrier n
  have carrierReads (a : Point) (ha : a ∈ C) (b : Point) : (⟨a,b⟩ₖ : Point) ∈ g ↔ b = j a := by
    rw [← at_iff_mem_kpair, class_at_iff, (restrictions n hn).2 a.val ha b.val]
    exact ⟨fun h => Subtype.ext (state.classMap_value a b.val h).symm, by rintro rfl; exact state.classMap_at a⟩
  have restriction := hullMapFromCarrier_spec (j := j) state.classMap_elementary state.classMap_fixes_naturals
    state.classMap_carrier fixedS fixedP (system.function n hn) carrierReads
  rw [expands n hn]
  refine ⟨restriction.1, fun a ha b => (restriction.2 a ha b).trans ?_⟩
  exact ⟨by rintro rfl; exact state.classMap_at a, fun edge => Subtype.ext (state.classMap_value a b.val edge).symm⟩

/-- Common fixed hulls use the canonical diagram at every time. -/
theorem Witness.constructible_fixed_hull_diagram {height κ W X U graph history : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (start : znth history 0 = (⟨U, graph⟩ₖ : V))
    (each : ∀ n ∈ (ω : V), IterationState height W X (znth history n) ∧
      Advances X (znth history n) (znth history (SetTheory.succ n))) :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let C := basePoint X
    ∀ index p : Point,
      (∀ n ∈ (ω : V), MapAt X (kpair.π₁ (znth history n)) index.val index.val) →
      (∀ n ∈ (ω : V), MapAt X (kpair.π₁ (znth history n)) p.val p.val) →
      let S := relativeConstructibleStage C index
      let H := definableHull (insert p (insert C C)) S
      ∃ maps : Point, CanonicalHullDiagram (⋃ˢ C) C S p (⟨graph, w.proper⟩ : Point) maps ∧
        CarrierSystem H maps ∧ ∀ n ∈ (ω : Point), ∀ a ∈ H, ∀ b : Point,
          (⟨a,b⟩ₖ : Point) ∈ znth maps n ↔ MapAt X (kpair.π₁ (znth history n.val)) a.val b.val := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  dsimp only
  intro index p fixedIndex fixedParam
  obtain ⟨maps, canonical, restrictions⟩ := w.constructible_hull_diagram_reads closed start each index p
  have time (n : Point) (hn : n ∈ (ω : Point)) : n.val ∈ (ω : V) :=
    (TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show n.val ∈ (ω : Point).val from hn)
  let restricted (n : Point) (hn : n ∈ (ω : Point)) := restrictions n hn (fixedIndex _ (time n hn)) (fixedParam _ (time n hn))
  refine ⟨maps, canonical, ⟨fun n hn => (restricted n hn).1, ?_⟩, fun n hn => (restricted n hn).2⟩
  intro n hn a ha b hb
  obtain ⟨_, _, state⟩ := (each n.val (time n hn)).1
  let j := state.classMap
  letI := IsFunction.of_mem (restricted n hn).1
  have atA : value (znth maps n) a = j a :=
    OpenTuring.SetTheory.Graphs.value_of_entry (((restricted n hn).2 a ha _).mpr (state.classMap_at a))
  have atB : value (znth maps n) b = j b :=
    OpenTuring.SetTheory.Graphs.value_of_entry (((restricted n hn).2 b hb _).mpr (state.classMap_at b))
  have same := state.classMap_elementary (.eq 0 1 : OpenTuring.FirstOrder.MembershipFragment.Formula 2) (![a,b] : Fin 2 → Point)
  change a = b ↔ j a = j b at same
  rw [atA, atB]
  exact ⟨same, Elementary.mem_iff state.classMap_elementary a b⟩

end OpenTuring.Theory.I0.Iteration
