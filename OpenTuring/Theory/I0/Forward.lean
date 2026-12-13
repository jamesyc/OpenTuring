module
public import OpenTuring.Theory.I0.ZFC
public import OpenTuring.Theory.I0.StageRestriction
public import OpenTuring.SetTheory.Rank.FoundationRankChoice
public import OpenTuring.SetTheory.Choice.FromChoice

/-! The successor-height branch of the reduction to a rank embedding. -/
@[expose] public section

open OpenTuring.OmegaInterpretation

namespace OpenTuring.Theory.I0

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Choice OpenTuring.SetTheory.Rank

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- If the witness height is a successor ordinal, its carrier
restriction supplies a rank embedding in the ambient model itself. -/
theorem Witness.models_rankChoice_or_successor_closed {height κ lower X U graph : V}
    (w : Witness height κ lower X U graph) (choice : V↓[ℒₛₑₜ] ⊧ Axiom.choice) :
    (V↓[ℒₛₑₜ] ⊧* rankChoiceTheory) ∨
      (∀ β < w.heightOrdinal.toOrdinal, β.succ < w.heightOrdinal.toOrdinal) := by
  obtain ⟨γ, j, fn, preserves, inside, moved⟩ | closed := w.rank_or_successor_closed
  · exact .inl (models_rankChoiceTheory (pointed_of_choice choice)
      (models_rank_embedding_of_function γ fn preserves ⟨κ, inside, moved⟩))
  · exact .inr closed

/-- The remaining consistency reduction is confined to successor-closed
witness heights. -/
theorem rankChoice_consistency_of_limit_models
    (limitModel : ∀ (M : Type) [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
      {height κ lower X U graph : M} (w : Witness height κ lower X U graph),
      (M↓[ℒₛₑₜ] ⊧ Axiom.choice) →
      (∀ β < w.heightOrdinal.toOrdinal, β.succ < w.heightOrdinal.toOrdinal) →
      ∃ (N : Type) (_ : Nonempty N) (s : SetStructure N),
        letI := s
        N↓[ℒₛₑₜ] ⊧* rankChoiceTheory)
    (consistent : Consistent zfcI0) : Consistent rankChoiceTheory := by
  apply consistent_iff_unprovable_bot.mpr
  intro contradiction
  apply (consistent_iff_unprovable_bot.mp consistent)
  apply SetTheory.complete.{0}
  intro M _ _ m
  let : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := models_of_subtheory (U := zfcI0) m
  have choice := m.models_set (show Axiom.choice ∈ zfcI0 from .inl (.inr rfl))
  have i0 := m.models_set (show properUltrapowerSentence ∈ zfcI0 from .inr rfl)
  obtain ⟨_, _, _, _, _, _, witness⟩ := models_iff_witness.mp i0
  rcases witness.models_rankChoice_or_successor_closed choice with here | limit
  · exact models_of_provable here contradiction
  · obtain ⟨N, inhabited, structureN, inner⟩ := limitModel M witness choice limit
    let := inhabited
    let := structureN
    have impossible : N↓[ℒₛₑₜ] ⊧ (⊥ : SetTheorySentence) := models_of_provable inner contradiction
    simp at impossible

end OpenTuring.Theory.I0
