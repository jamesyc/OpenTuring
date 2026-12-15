module
public import OpenTuring.SetTheory.Graphs.FunctionFamilies
public import OpenTuring.SetTheory.Recursion.FoundationSemantics

/-! The represented history of an arbitrary definable ordinal recursion. -/
@[expose] public section

namespace OpenTuring.SetTheory.Recursion

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.SetTheory.Replacement
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every ordinal initial segment is represented by an actual recursion
attempt.  Its entries agree with the definable recursion function. -/
theorem transfiniteRec_attempt (F : V → V) (defined : ℒₛₑₜ-function₁[V] F)
    (α : Ordinal V) :
    ∃ history, IsAttempt F history ∧ lh history = (α : V) ∧
      ∀ β ∈ (α : V), znth history β = transfiniteRec F defined β := by
  obtain ⟨history, attempt, length⟩ := attempt_function_exists F defined α
  refine ⟨history, attempt, length, fun β hβ => ?_⟩
  let b := (α.ordinal.of_mem hβ).toOrdinal
  have bound : (b : V) ⊆ (α : V) := α.ordinal.toIsTransitive.transitive β hβ
  have cut : history ↾ β = replAttemptOrEmpty F defined b :=
    IsAttempt.isAttempt_restrict_eq_of_le (α := α) (β := b) bound attempt
      (replAttemptOrEmpty_aux F defined b) length (lh_replAttemptOrEmpty_eq F defined b)
  have entry := attempt.1.znth (length.symm ▸ hβ)
  have computes := (attempt.2 β (length.symm ▸ hβ) _).mp entry
  have ordinal : IsOrdinal β := α.ordinal.of_mem hβ
  rw [transfiniteRec, ite_eq_left ordinal]
  change znth history β = F (replAttemptOrEmpty F defined b)
  rw [← cut]
  exact computes

/-- The history is an internal sequence, even when the model's ordinals
are not externally well-founded. -/
theorem transfiniteRec_history (F : V → V) (defined : ℒₛₑₜ-function₁[V] F)
    (α : Ordinal V) :
    ∃ history, Seq history ∧ lh history = (α : V) ∧
      (∀ β ∈ (α : V), znth history β = transfiniteRec F defined β) ∧
      transfiniteRec F defined (α : V) = F history := by
  let r := transfiniteRec F defined
  have rDef : ℒₛₑₜ-function₁[V] r := transfiniteRec_definable defined
  let values := repl r rDef (α : V)
  let history := functionGraphOver (α : V) r rDef
  have graph : history ∈ values ^ (α : V) :=
    functionGraphOver_function _ _ r rDef fun β hβ =>
      (repl_spec rDef).mpr ⟨β, hβ, rfl⟩
  have sequence : Seq history :=
    ⟨IsFunction.of_mem graph, α, domain_eq_of_mem_function graph, α.ordinal⟩
  have length : lh history = (α : V) :=
    sequence.lh_eq_of (domain_eq_of_mem_function graph)
  refine ⟨history, sequence, length, ?_, ?_⟩
  · intro β hβ
    exact sequence.znth_eq_of_mem
      ((functionGraphOver_apply _ r rDef β _).mpr ⟨hβ, rfl⟩)
  · exact transfiniteRec_spec F defined α

end OpenTuring.SetTheory.Recursion
