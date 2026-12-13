module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingCritical
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingLength
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingSmallDomains
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Clock

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The least ordinal where history-dependent choice fails is regular:
a shorter cofinal sequence and choice at all shorter lengths would
construct a branch at that ordinal as well. -/
theorem least_failure_regular (δ : Ordinal V) (bad : ¬HistoryChoice δ.val)
    (short : ∀ α : Ordinal V, α < δ → HistoryChoice α.val) : RegularLength δ.val := by
  classical
  intro α ha s fn
  by_contra unbounded
  let a := (δ.ordinal.of_mem ha).toOrdinal
  have cofinal (i : V) (hi : i ∈ δ.val) : ∃ j ∈ a.val, i ⊆ value s j := by
    by_contra no
    apply unbounded ⟨i,hi,?_⟩
    intro z hz
    obtain ⟨j,edge⟩ := mem_range_iff.mp hz
    obtain ⟨hj,inside⟩ := mem_of_mem_functions fn edge
    letI := IsFunction.of_mem fn
    rcases lt_or_ge (δ.ordinal.of_mem inside).toOrdinal (δ.ordinal.of_mem hi).toOrdinal with before | le
    · exact before
    · exact False.elim (no ⟨j,hj,(value_of_entry edge).symm ▸ (show i ⊆ z from le)⟩)
  exact bad (fun Y => choice_at_cofinal_height a δ fn cofinal (short a ha) (fun β hb => short β hb Y))

end OpenTuring.SetTheory.Forcing.Iteration
