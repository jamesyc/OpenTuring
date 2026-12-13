module
public import OpenTuring.SetTheory.Classes.Coded.Sequences
public import OpenTuring.SetTheory.Classes.NumericFormulaWords
public import OpenTuring.SetTheory.Rank.SuccessorClosure

public section

open OpenTuring.SetTheory.Classes (DefinedSubset)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords

open OpenTuring.OmegaInterpretation (ofNat_injective)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Graphs (functionGraphOver functionGraphOver_apply mem_functionGraphOver functionGraphOver_function)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

export OpenTuring.SetTheory.Classes (NumericWord)

/-- Every internally finite formula word has an equivalent word in the
rank carrier. Clear unused operands before encoding the node records. -/
theorem formula_word_in_carrier (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) {w : V} (formed : IsFormulaWord w) :
    ∃ u ∈ cumulativeLevel (γ.succ : V), IsFormulaWord u ∧ lh u = lh w ∧
      (∀ i ∈ lh w, nodeArity u i = nodeArity w i) ∧
      NumericWord u ∧
      ∀ d i args, Satisfies d u i args ↔ Satisfies d w i args := by
  obtain ⟨u, fn, result⟩ := OpenTuring.SetTheory.Classes.normalize_formula_word_in (cumulativeLevel (γ : V))
    (fun _ a _ b _ x _ y => pair_at_limit γ closed (naturals _ a) (pair_at_limit γ closed
      (naturals _ b) (pair_at_limit γ closed (naturals _ x) (naturals _ y)))) formed
  refine ⟨u, ?_, result⟩
  rw [OpenTuring.SetTheory.Rank.level_succ, mem_power_iff]
  intro p hp
  obtain ⟨i, iIn, x, xIn, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn p hp)
  exact pair_at_limit γ closed (naturals _ ((show IsOrdinal (ω : V) from inferInstance).toIsTransitive.transitive
    _ formed.2.1 i iIn)) xIn

theorem defined_subset_carrier_word (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) {x d : V} (definition : DefinedSubset x d) :
    ∃ w ∈ cumulativeLevel (γ.succ : V), IsFormulaWord w ∧ ∃ i ∈ lh w, ∃ params,
      params ∈ tupleUniverse d ∧ nodeArity w i = SetTheory.succ (lh params) ∧
      ∀ a ∈ d, a ∈ x ↔ Satisfies d w i (params ⁀' a) := by
  obtain ⟨word, formed, i, iIn, params, tuple, length, holds⟩ := definition
  obtain ⟨w, carrier, well, sameLength, arity, _, evaluates⟩ := formula_word_in_carrier γ closed naturals formed
  exact ⟨w, carrier, well, i, sameLength.symm ▸ iIn, params, tuple, (arity i iIn).trans length,
    fun a ha => (holds a ha).trans (evaluates d i (params ⁀' a)).symm⟩

end OpenTuring.SetTheory.RelativeHierarchy
