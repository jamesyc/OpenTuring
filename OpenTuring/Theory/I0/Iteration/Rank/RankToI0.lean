module
public import OpenTuring.Theory.I0.Iteration.Limit.StageMaps
public import OpenTuring.Theory.I0.Iteration.Classes.Uniformization
public import OpenTuring.Theory.I0.Iteration.Rank.RankCriticalPoint

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint TransitiveClass)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary restrictedGraph)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (a b : V) => a ∈ b)

/-- The canonical measure and the proper lower graph witness the target
at this very rank and critical ordinal. -/
theorem proper_witness_at_rank (γ κ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    {code : V} (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (moved : ∃ x ∈ cumulativeLevel (γ.succ.succ : V), ¬At E code x x)
    (below : κ < γ) (changes : ¬At E code (κ : V) κ) (before : ∀ a ∈ (κ : V), At E code a a)
    (dc : OpenTuring.SetTheory.Choice.PointedDC V) :
    let W := cumulativeLevel (γ : V)
    let X := cumulativeLevel (γ.succ : V)
    let seed := restrictedGraph code W
    Witness (γ : V) (κ : V) W X (derivedMeasure X code seed) seed := by
  let W := cumulativeLevel (γ : V)
  let X := cumulativeLevel (γ.succ : V)
  let D := cumulativeLevel (γ.succ.succ : V)
  let seed := restrictedGraph code W
  let U := derivedMeasure X code seed
  letI := OpenTuring.SetTheory.Classes.class_zf X
  have naturals : (ω : V) ⊆ W := subset_trans (RankStatement.embedding_height_infinite γ coded moved) (OpenTuring.SetTheory.Rank.ordinal_subset_level γ)
  have widen : W ⊆ X := cumulativeLevel_mono (le_of_lt γ.lt_succ)
  have wide : X ⊆ D := cumulativeLevel_mono (le_of_lt γ.succ.lt_succ)
  have filter := ultrafilter_from_rank_embedding γ closed coded
  have ultrafilter : UltrafilterOn X U := (ultrafilter_eval X U).mp filter
  have witnesses := derived_measure_has_witnesses γ closed coded moved
  have values := canonical_measure_has_values γ closed coded moved dc
  have identified := canonical_collapse_identifies γ closed coded moved dc
  obtain ⟨fixedX, fixedHeight, graph⟩ := canonical_collapse_rank γ closed coded moved dc
  obtain ⟨j, maps, elementary⟩ := collapse_elementary_self ultrafilter witnesses values identified
  have fixed : j (basePoint X) = basePoint X := Subtype.ext ((maps (basePoint X) X).mp fixedX).symm
  have fixedNatural (a : ConstructiblePoint X) (inside : a ∈ (ω : ConstructiblePoint X)) : j a = a := by
    have natural : a.val ∈ (ω : V) := by
      simpa only [(TransitiveClass.omega_val TransitiveClass.ContainsOmega.omega_mem)] using (show a.val ∈ (ω : ConstructiblePoint X).val from inside)
    have inX := widen _ (naturals _ natural)
    have unchanged := fixes_natural_ordinals (OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ) coded _ natural (wide _ inX)
    exact Subtype.ext ((maps a a.val).mp ((graph _ inX _).mpr unchanged)).symm
  have kIn : (κ : V) ∈ X := widen _ (OpenTuring.SetTheory.Rank.ordinal_subset_level γ _ below)
  have fixedBelow (a : V) (ha : a ∈ (κ : V)) : MapAt X U a a := by
    have inW := OpenTuring.SetTheory.Rank.ordinal_subset_level γ a (γ.ordinal.toIsTransitive.transitive κ.val below a ha)
    exact (graph a (widen _ inW) a).mpr (before a ha)
  obtain ⟨properGraph, belongs⟩ := canonical_proper_restriction γ closed coded moved dc
  exact ⟨even_of_succ_closed γ closed, κ.ordinal, below, rfl, rfl, filter,
      canonical_realizes_ultrapower γ closed coded moved dc, fixedX, fixedHeight,
      fun fix => changes ((graph _ kIn _).mp fix), fixedBelow, restricts_iff.mp properGraph, belongs,
      stage_graphs_from_self γ closed naturals rfl elementary maps fixed fixedNatural⟩

end OpenTuring.Theory.I0.Iteration
