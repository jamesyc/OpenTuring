module
public import OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.Semantics
public import OpenTuring.Theory.NF.FiniteAxioms.NumericalLocality

/-! Restriction of represented bounded truth witnesses. A witness is an
actual set in the host ZF model. Its intersection with the cutoff is another
actual witness, and smaller cutoffs inherit satisfaction. The proofs work
for arbitrary internal cutoffs, including nonstandard natural numbers.
No existence of a witness at a positive cutoff is asserted here. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder OpenTuring.OmegaInterpretation
open Numerical

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V

theorem clauseSatisfied_congr (clause : Clause) {first second cutoff : V}
    (agreement : ∀ number : N, number.val ∈ cutoff →
      (number.val ∈ first ↔ number.val ∈ second)) :
    ClauseSatisfied clause first cutoff ↔ ClauseSatisfied clause second cutoff := by
  apply forall_congr' fun numbers => ?_
  apply imp_congr_right fun bounded => ?_
  exact clause_eval_congr clause (truthPredicate first) (truthPredicate second)
    numbers (fun atom member => agreement _ (bounded atom member))

theorem satisfied_congr {first second cutoff : V}
    (agreement : ∀ number : N, number.val ∈ cutoff →
      (number.val ∈ first ↔ number.val ∈ second)) :
    Satisfied first cutoff ↔ Satisfied second cutoff :=
  forall_congr' fun clause => clauseSatisfied_congr clause agreement

theorem ClauseSatisfied.mono_cutoff {clause : Clause} {truth smaller larger : V}
    (satisfied : ClauseSatisfied clause truth larger) (included : smaller ⊆ larger) :
    ClauseSatisfied clause truth smaller :=
  fun numbers bounded => satisfied numbers (fun atom member => included _ (bounded atom member))

theorem Satisfied.mono_cutoff {truth smaller larger : V}
    (satisfied : Satisfied truth larger) (included : smaller ⊆ larger) :
    Satisfied truth smaller :=
  fun clause => (satisfied clause).mono_cutoff included

/-- Intersection with the represented cutoff removes every unused truth
entry while preserving the meaning of every bounded clause instance. -/
theorem satisfied_inter_cutoff (truth cutoff : V) :
    Satisfied (truth ∩ cutoff) cutoff ↔ Satisfied truth cutoff := by
  apply satisfied_congr
  intro number inside
  simp only [mem_inter_iff,inside,and_true]

theorem Satisfied.restrict {truth smaller larger : V}
    (satisfied : Satisfied truth larger) (included : smaller ⊆ larger) :
    Satisfied (truth ∩ smaller) smaller :=
  (satisfied_inter_cutoff truth smaller).mpr (satisfied.mono_cutoff included)

theorem sat_inter_cutoff (truth cutoff : V) :
    satDef.Evalb ![truth ∩ cutoff,cutoff] ↔ satDef.Evalb ![truth,cutoff] :=
  (sat_value _ _).trans ((satisfied_inter_cutoff truth cutoff).trans (sat_value _ _).symm)

/-- A bounded witness can always be chosen from the host powerset of the
cutoff. This is a normalization theorem, not an existence assumption. -/
theorem exists_bounded_iff (cutoff : V) :
    (∃ truth ∈ ℘ cutoff, Satisfied truth cutoff) ↔ ∃ truth, Satisfied truth cutoff := by
  constructor
  · rintro ⟨truth,_,satisfied⟩
    exact ⟨truth,satisfied⟩
  · rintro ⟨truth,satisfied⟩
    refine ⟨truth ∩ cutoff,mem_power_iff.mpr ?_,(satisfied_inter_cutoff truth cutoff).mpr satisfied⟩
    intro x member
    exact (mem_inter_iff.mp member).2

/-- The zero cutoff has no bounded instances, so the empty truth set is an
actual witness. The proof uses the literal atom support of every clause. -/
theorem satisfied_empty_cutoff (truth : V) : Satisfied truth (∅ : V) := by
  intro clause numbers bounded
  obtain ⟨atom,member⟩ := support_atom clause
  exact False.elim (not_mem_empty (bounded atom member))

theorem sat_empty_cutoff : satDef.Evalb ![(∅ : V),(∅ : V)] :=
  (sat_value _ _).mpr (satisfied_empty_cutoff _)

end OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction
