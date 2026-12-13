module
public import OpenTuring.SetTheory.Classes.Coded.MapOperations
public import OpenTuring.Theory.I0.Iteration.Limit.CarrierDiagramDefinition
public import OpenTuring.Theory.I0.Iteration.Limit.CarrierLimitTail
public import OpenTuring.SetTheory.Rank.FoundationSemantics

public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation
namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory


variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun (a b : V) => a ∈ b)

@[expose] def CarrierTailHistory (history : V) : Prop :=
  ∀ n ∈ (ω : V), ∀ i ∈ (ω : V),
    znth (znth history (SetTheory.succ n)) i = znth (znth history n) (SetTheory.succ i)

private theorem tailHistory_definable : ℒₛₑₜ-predicate[V] (CarrierTailHistory : V → Prop) := by
  unfold CarrierTailHistory
  definability

private theorem tailHistory_shift (h : V) (history : CarrierTailHistory h) :
    ∃ tail, CarrierTailHistory tail ∧ ∀ n ∈ (ω : V), znth tail n = znth h (SetTheory.succ n) := by
  let f (n : V) := znth h (SetTheory.succ n)
  have defined : ℒₛₑₜ-function₁[V] f := by unfold f; definability
  obtain ⟨tail, _, _, reads⟩ := sequence_of_natural_function f defined
  refine ⟨tail, ?_, reads⟩
  intro n hn i hi
  rw [reads n hn, reads _ (ω_succ_closed hn)]
  exact history _ (ω_succ_closed hn) i hi

/-- An internal shift induction identifies each original carrier map
with the head of its tail, and reads badness at that time at the
front of the corresponding tail. No arithmetic on times is needed. -/
theorem carrier_tail_facts (C : V) :
    ∀ n ∈ (ω : V), ∀ h : V, CarrierTailHistory h →
      znth (znth h 0) n = znth (znth h n) 0 ∧
      ((∀ t ∈ (ω : V), CarrierSystem C (znth h t)) →
        ∀ a ∈ C, CarrierBad C (znth h n) (⟨(0 : V), a⟩ₖ : V) ↔
          CarrierBad C (znth h 0) (⟨n, a⟩ₖ : V)) := by
  let P (n : V) := ∀ h : V, CarrierTailHistory h →
    znth (znth h 0) n = znth (znth h n) 0 ∧
      ((∀ t ∈ (ω : V), CarrierSystem C (znth h t)) →
        ∀ a ∈ C, CarrierBad C (znth h n) (⟨(0 : V), a⟩ₖ : V) ↔
          CarrierBad C (znth h 0) (⟨n, a⟩ₖ : V))
  have defined : ℒₛₑₜ-predicate[V] P := by
    letI := tailHistory_definable (V := V)
    letI := carrierSystem_definable C
    letI := carrierBad_definable C
    unfold P
    definability
  apply naturalNumber_induction P defined
  · exact fun _ _ => ⟨rfl, fun _ _ _ => Iff.rfl⟩
  · intro n hn previous h history
    obtain ⟨tail, tailHistory, shift⟩ := tailHistory_shift h history
    have known := previous tail tailHistory
    have head := known.1
    rw [shift 0 zero_mem_ω, shift n hn] at head
    refine ⟨(history 0 zero_mem_ω n hn).symm.trans head, ?_⟩
    intro systems a ha
    have tailSystems (i : V) (hi : i ∈ (ω : V)) : CarrierSystem C (znth tail i) := by
      rw [shift i hi]
      exact systems _ (ω_succ_closed hi)
    have before := known.2 tailSystems a ha
    rw [shift 0 zero_mem_ω, shift n hn] at before
    have shifted := (systems 0 zero_mem_ω).tail_bad_iff
      (history 0 zero_mem_ω) (mem_prod_iff.mpr ⟨n, hn, a, ha, rfl⟩)
    exact before.trans (by simpa only [shiftCarrierPair, kpair.π₁_kpair, kpair.π₂_kpair] using shifted)

end OpenTuring.Theory.I0.Iteration
