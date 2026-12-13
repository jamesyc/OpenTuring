module
public import OpenTuring.Theory.I0.Witness
public import OpenTuring.SetTheory.Classes.FoundationSatisfactionRestriction
public import OpenTuring.SetTheory.Classes.RelativeConstructibleStages

/-! Restrict the proper ultrapower map to a fixed transitive set. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Rank

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every fixed transitive member of the constructible class has an internally
elementary set-sized restriction of the ultrapower embedding. -/
theorem Witness.restricts_fixed_transitive {height κ lower X U graph M : V}
    (w : Witness height κ lower X U graph) (inClass : RelativeConstructible X M)
    (transitive : IsTransitive M) (fixed : MapAt X U M M) :
    ∃ h, Restricts X U M M h ∧ PreservesSatisfaction M M h := by
  obtain ⟨a, aOrdinal, aContains⟩ := inClass
  obtain ⟨b, g, bOrdinal, _, _, map, coded⟩ := (stage_graphs X U).mp w.stages a aOrdinal
  let D := relativeConstructibleStage X a
  let T := relativeConstructibleStage X b
  have preserves : PreservesSatisfaction D T g :=
    (preservesSatisfaction_defines.iff ![D, T, g]).mp coded
  obtain ⟨h, fn, lookup, elemental⟩ := fixed_transitive_restriction map.1 preserves
    (stages_transitive X aOrdinal.toOrdinal) (stages_transitive X bOrdinal.toOrdinal)
    transitive aContains ((map.map_iff aContains).mp fixed)
  refine ⟨h, ⟨fn, ?_⟩, elemental⟩
  intro x inside y
  exact (lookup x inside y).trans ((map.map_iff ((stages_transitive X aOrdinal.toOrdinal).transitive M aContains x inside)).symm)

/-- The internally elementary carrier map moves the witness's critical point. -/
theorem Witness.restricts_carrier {height κ lower X U graph : V} (w : Witness height κ lower X U graph) :
    ∃ h ∈ X ^ X, PreservesSatisfaction X X h ∧ κ ∈ X ∧ ⟨κ, κ⟩ₖ ∉ h := by
  have transitive : IsTransitive X := w.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive w.heightOrdinal.toOrdinal.succ
  obtain ⟨h, restriction, elementary⟩ :=
    w.restricts_fixed_transitive (base_in_class X) transitive w.fixesCarrier
  have inside : κ ∈ X := by
    rw [w.carrier]
    apply cumulativeLevel_mono (le_of_lt w.heightOrdinal.toOrdinal.lt_succ)
    exact w.lowerLevel ▸ w.moves_lower.1
  exact ⟨h, restriction.1, elementary, inside, fun edge => w.movesCritical ((restriction.map_iff inside).mpr edge)⟩

/-- A successor height already gives the rank-embedding witness in the
ambient model. The other case has successor-closed height. -/
theorem Witness.rank_or_successor_closed {height κ lower X U graph : V}
    (w : Witness height κ lower X U graph) :
    (∃ γ : Ordinal V, let D := cumulativeLevel (γ.succ.succ : V)
      ∃ j ∈ D ^ D, PreservesSatisfaction D D j ∧ κ ∈ D ∧ ⟨κ, κ⟩ₖ ∉ j) ∨
    (∀ β < w.heightOrdinal.toOrdinal, β.succ < w.heightOrdinal.toOrdinal) := by
  classical
  by_cases closed : ∀ β < w.heightOrdinal.toOrdinal, β.succ < w.heightOrdinal.toOrdinal
  · exact .inr closed
  · push Not at closed
    obtain ⟨β, below, stays⟩ := closed
    have le : β.succ ≤ w.heightOrdinal.toOrdinal := Ordinal.subset_succ_iff.mpr below
    have heightEq := le_antisymm stays le
    have rankEq : X = cumulativeLevel (β.succ.succ : V) :=
      w.carrier.trans
        (congrArg (fun a : V => cumulativeLevel (SetTheory.succ a)) (congrArg Ordinal.val heightEq))
    exact .inl ⟨β, rankEq ▸ w.restricts_carrier⟩

end OpenTuring.Theory.I0
