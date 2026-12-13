module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingReflectedLevels
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingScheduleGrowth

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Graphs (pair_components_in)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The full-domain encoding at a direct stage is uniquely determined
by a bounded prefix followed by the canonical empty names. -/
theorem direct_thread_prefix {steps cuts p : V} (κ : Ordinal V) (direct : κ.val ∈ cuts)
    (rows : ∀ i ∈ κ.val, value steps i ∈ cumulativeLevel κ.val) (legal : p ∈ limitPoset steps cuts κ.val) :
    ∃ b ∈ κ.val, p ↾ b ∈ cumulativeLevel κ.val ∧ p = (p ↾ b) ∪ ((κ.val \ b) ×ˢ ({∅} : V)) := by
  classical
  have t := mem_limit.mp legal
  obtain ⟨b,hb,empty⟩ := t.support κ.val direct κ.ordinal (subset_refl _)
  have coord := (OpenTuring.SetTheory.Rank.level_transitive κ).transitive _ (rows b hb) _ (t.legal b hb)
  have small := (pair_components_in (OpenTuring.SetTheory.Rank.level_transitive κ) (show (⟨p ↾ b,value p b⟩ₖ : V) ∈ cumulativeLevel κ.val from coord)).1
  refine ⟨b,hb,small,mem_ext_iff.mpr fun z => ?_⟩
  letI := t.fn
  constructor
  · intro hz
    obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function t.function z hz)
    by_cases old : i ∈ b
    · exact mem_union_iff.mpr (.inl (kpair_mem_restrict_iff.mpr ⟨hz,old⟩))
    · exact mem_union_iff.mpr (.inr (kpair_mem_iff.mpr ⟨mem_sdiff_iff.mpr ⟨hi,old⟩,
        mem_singleton_iff.mpr ((value_of_entry hz).symm.trans (empty i hi old))⟩))
  · intro hz
    rcases mem_union_iff.mp hz with early | late
    · exact restrict_subset p b _ early
    · obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod_iff.mp late
      obtain ⟨inκ,outside⟩ := mem_sdiff_iff.mp hi
      have old := function_value_entry t.function inκ
      exact ((empty i inκ outside).trans (mem_singleton_iff.mp hx).symm) ▸ old

end OpenTuring.SetTheory.Forcing.Iteration
