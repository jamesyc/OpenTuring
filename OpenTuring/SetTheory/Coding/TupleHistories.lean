module
public import OpenTuring.SetTheory.Coding.FormulaWords
public import OpenTuring.SetTheory.Graphs.FunctionFamilies
public import OpenTuring.SetTheory.Recursion.FoundationSequences

/-! Internally finite parameter tuples are functions with a natural-number domain. -/
@[expose] public section
namespace OpenTuring.SetTheory.Coding.FormulaWords
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem tupleUniverse_eq_histories (S : V) : tupleUniverse S = historySpace (ω : V) S := by
  apply mem_ext_iff.mpr
  intro t
  rw [mem_tupleUniverse, mem_historySpace]
  constructor
  · rintro ⟨seq, finite, bounded⟩
    exact ⟨lh t, finite, OpenTuring.SetTheory.Recursion.seq_function_into seq bounded⟩
  · rintro ⟨n, hn, fn⟩
    have seq : Seq t := ⟨IsFunction.of_mem fn, n, domain_eq_of_mem_function fn, IsOrdinal.nat hn⟩
    refine ⟨seq, (seq.lh_eq_of (domain_eq_of_mem_function fn)).symm ▸ hn, ?_⟩
    intro y hy
    obtain ⟨i, edge⟩ := mem_range_iff.mp hy
    exact (mem_of_mem_functions fn edge).2

end OpenTuring.SetTheory.Coding.FormulaWords
