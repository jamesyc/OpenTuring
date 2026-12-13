module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularInaccessible
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularLimitClock
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularTail

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice
open OpenTuring.SetTheory.Rank (cumulativeLevel)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A closed tail transfers choice and a bound from the initial
extension at the same checked index and target in the full extension. -/
theorem factored_short_width {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {Q order one : V} (laws : Iteration.OrderLaws Q order one) (K : GroundGeneric Q (Refines order))
    (α : Ordinal V) (θ : V) (dc : HistoryChoice α.val)
    (closed : ClosedChoice.ClosedThrough Q order α)
    (limits : ∀ s ∈ θ ^ α.val, ∃ b ∈ θ, range s ⊆ b)
    (e : GenericExtension laws.2.1 K laws.1 ≃ W)
    (edges : ∀ a b, a ∈ b ↔ e a ∈ e b) :
    let j := check laws.2.1 K laws.1 one
    HistoryChoice (e (j α.val)) ∧ ∀ s ∈ e (j θ) ^ e (j α.val), ∃ b ∈ e (j θ), range s ⊆ b := by
  letI := generic_extension_zf laws.2.1 K laws.1 laws.2.2.1 laws.2.2.2
  have tail := closed_tail_preserves_bound laws.2.1 K laws.1 laws.2.2.1 laws.2.2.2 α θ dc closed limits
  have choice := closed_history_choice laws.2.1 K laws.1 laws.2.2.1 laws.2.2.2 α dc closed
  exact ⟨(history_choice_equiv e edges _).mp choice,(range_bounds_equiv e edges _ _).mp tail⟩

/-- Both branches of the width policy have short range bounds in a
prefix whose forcing lies below a smaller inaccessible cutoff. -/
theorem small_limit_prefix_bounds {Q order one : V} (laws : Iteration.OrderLaws Q order one)
    (H : GroundGeneric Q (Refines order)) (γ μ α : Ordinal V) (θ : V) (less : μ < γ) (index : α < γ)
    (big : Iteration.Inaccessible μ.val) (small : Q ∈ cumulativeLevel μ.val)
    (supply : ∀ a : Ordinal V, a < γ → ∃ ν : Ordinal V, a < ν ∧ ν < γ ∧ Iteration.Inaccessible ν.val)
    (policy : (Iteration.Inaccessible γ.val ∧ θ = γ.val) ∨ θ = Iteration.successorCardinal γ.val)
    (dc : letI := generic_extension_zf laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
      HistoryChoice (check laws.2.1 H laws.1 one α.val)) :
    letI := generic_extension_zf laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
    let f := check laws.2.1 H laws.1 one
    ∀ s ∈ f θ ^ f α.val, ∃ b ∈ f θ, range s ⊆ b := by
  letI := generic_extension_zf laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
  let j := checkEmbedding laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
  rcases policy with ⟨γbig,rfl⟩ | rfl
  · let g := (j.map_ordinal γ.val γ.ordinal).toOrdinal
    have γsmall : Q ∈ cumulativeLevel γ.val :=
      OpenTuring.SetTheory.Rank.cumulativeLevel_mono less.le _ small
    have big' := small_preserves_inaccessible laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2 γ γbig γsmall
    exact inaccessible_regular g big' _ ((j.mem_iff _ _).mpr index)
  · exact small_stage_bounds laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2 γ μ α less index big small supply dc

/-- At the singular limit branch of the ground schedule, the bounds
from the closed factorizations give the checked width its required
regularity and shorter dependent choice in the full extension. -/
theorem singular_limit_width {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (j : MembershipEndEmbedding V W) (γ : Ordinal V) (pos : ⊥ < γ)
    (supply : ∀ a : Ordinal V, a < γ → ∃ ν : Ordinal V, a < ν ∧ ν < γ ∧ Iteration.Inaccessible ν.val)
    (failure : ¬Iteration.Inaccessible γ.val)
    (dc : ∀ x ∈ j.toEmbedding γ.val, HistoryChoice x)
    (bounds : ∀ a ∈ γ.val, ∀ f ∈ j.toEmbedding (Iteration.successorCardinal γ.val) ^ j.toEmbedding a,
      ∃ b ∈ j.toEmbedding (Iteration.successorCardinal γ.val), range f ⊆ b) :
    RegularLength (j.toEmbedding (Iteration.successorCardinal γ.val)) ∧
      ∀ b ∈ j.toEmbedding (Iteration.successorCardinal γ.val), HistoryChoice b := by
  obtain ⟨κ,low,s,clock,cofinal⟩ := clock_of_not_inaccessible γ pos supply failure
  exact ⟨j.successor_regular_of_short_bounds γ κ low clock cofinal bounds,
    j.short_choice_at_singular_successor κ γ low clock cofinal dc⟩

/-- At a limit stage, the same short rows control both the regular and
singular branches of the ground width policy. -/
theorem limit_width_of_short_rows {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (j : MembershipEndEmbedding V W) (γ : Ordinal V) (θ : V) (pos : ⊥ < γ)
    (supply : ∀ a : Ordinal V, a < γ → ∃ ν : Ordinal V, a < ν ∧ ν < γ ∧ Iteration.Inaccessible ν.val)
    (policy : (Iteration.Inaccessible γ.val ∧ θ = γ.val) ∨
      (¬Iteration.Inaccessible γ.val ∧ θ = Iteration.successorCardinal γ.val))
    (rows : ∀ a ∈ γ.val, HistoryChoice (j.toEmbedding a) ∧
      ∀ f ∈ j.toEmbedding θ ^ j.toEmbedding a, ∃ b ∈ j.toEmbedding θ, range f ⊆ b) :
    RegularLength (j.toEmbedding θ) ∧ ∀ b ∈ j.toEmbedding θ, HistoryChoice b := by
  have dc (a : W) (ha : a ∈ j.toEmbedding γ.val) : HistoryChoice a := by
    obtain ⟨b,hb,rfl⟩ := (j.mem_image a γ.val).mp ha
    exact (rows b hb).1
  rcases policy with ⟨_,rfl⟩ | ⟨failure,rfl⟩
  · refine ⟨fun a ha => ?_,dc⟩
    obtain ⟨b,hb,rfl⟩ := (j.mem_image a γ.val).mp ha
    exact (rows b hb).2
  · exact singular_limit_width j γ pos supply failure dc fun a ha => (rows a ha).2

end OpenTuring.SetTheory.Forcing
