module
public import OpenTuring.SetTheory.Graphs.FiniteTupleSurjection
public import OpenTuring.SetTheory.Graphs.FunctionRestriction
public import OpenTuring.SetTheory.Graphs.FunctionImage

/-! Every internally finite tuple from an increasing omega-chain is
contained in one stage.  The induction runs over model naturals. -/
@[expose] public section

namespace OpenTuring.SetTheory.Recursion

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Coding.FormulaWords

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (stages : V → V) (defined : ℒₛₑₜ-function₁[V] stages)

noncomputable def chainUnion : V := ⋃ˢ repl stages defined (ω : V)

theorem mem_chainUnion (x : V) : x ∈ chainUnion stages defined ↔ ∃ n ∈ (ω : V), x ∈ stages n := by
  rw [chainUnion, mem_sUnion_iff]
  constructor
  · rintro ⟨level, appears, inside⟩
    obtain ⟨n, natural, rfl⟩ := (repl_spec _).mp appears
    exact ⟨n, natural, inside⟩
  · rintro ⟨n, natural, inside⟩
    exact ⟨stages n, (repl_spec _).mpr ⟨n, natural, rfl⟩, inside⟩

include defined in
theorem increasing_nat_mono
    (increasing : ∀ n ∈ (ω : V), stages n ⊆ stages (SetTheory.succ n))
    {m n : V} (mNat : m ∈ (ω : V)) (nNat : n ∈ (ω : V)) (included : m ⊆ n) :
    stages m ⊆ stages n := by
  let P (n : V) := ∀ m ∈ n, stages m ⊆ stages n
  have predicate : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  have all : ∀ n ∈ (ω : V), P n := by
    apply naturalNumber_induction P predicate
    · intro m hm
      exact (not_mem_empty (by simpa only [zero_def] using hm)).elim
    · intro n nNat previous m hm
      rcases mem_succ_iff.mp hm with same | below
      · simpa only [same] using increasing n nNat
      · exact subset_trans (previous m below) (increasing n nNat)
  let _ := IsOrdinal.nat mNat
  let _ := IsOrdinal.nat nNat
  rcases IsOrdinal.subset_iff.mp included with rfl | below
  · exact subset_refl _
  · exact all n nNat m below

theorem tuple_in_one_stage
    (increasing : ∀ n ∈ (ω : V), stages n ⊆ stages (SetTheory.succ n))
    {tuple : V} (formed : tuple ∈ tupleUniverse (chainUnion stages defined)) :
    ∃ n ∈ (ω : V), tuple ∈ tupleUniverse (stages n) := by
  let whole := chainUnion stages defined
  let P (length : V) := ∀ tuple ∈ whole ^ length,
    ∃ n ∈ (ω : V), range tuple ⊆ stages n
  have predicate : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  have all : ∀ length ∈ (ω : V), P length := by
    apply naturalNumber_induction P predicate
    · intro tuple fn
      refine ⟨0, zero_mem_ω, fun y hy => ?_⟩
      obtain ⟨x, edge⟩ := mem_range_iff.mp hy
      have impossible := (mem_of_mem_functions fn edge).1
      exact (not_mem_empty (by simpa only [zero_def] using impossible)).elim
    · intro length _ previous tuple fn
      have prefixFn := restrict_function fn (show length ⊆ SetTheory.succ length by simp)
      obtain ⟨n, nNat, prefixBound⟩ := previous (tuple ↾ length) prefixFn
      have lastIn : value tuple length ∈ whole :=
        (mem_of_mem_functions fn (function_value_entry fn (mem_succ_self length))).2
      obtain ⟨m, mNat, lastBound⟩ := (mem_chainUnion stages defined _).mp lastIn
      have bounds (y : V) (hy : y ∈ range tuple) : y ∈ stages n ∨ y ∈ stages m := by
        obtain ⟨i, edge⟩ := mem_range_iff.mp hy
        rcases mem_succ_iff.mp (mem_of_mem_functions fn edge).1 with rfl | earlier
        · let _ := IsFunction.of_mem fn
          exact .inr (value_of_entry edge ▸ lastBound)
        · exact .inl (prefixBound y (mem_range_of_kpair_mem
            (kpair_mem_restrict_iff.mpr ⟨edge, earlier⟩)))
      rcases le_total (IsOrdinal.nat nNat).toOrdinal (IsOrdinal.nat mNat).toOrdinal with h | h
      · refine ⟨m, mNat, fun y hy => ?_⟩
        exact (bounds y hy).elim (increasing_nat_mono stages defined increasing nNat mNat h y) id
      · refine ⟨n, nNat, fun y hy => ?_⟩
        exact (bounds y hy).elim id (increasing_nat_mono stages defined increasing mNat nNat h y)
  obtain ⟨sequence, finite, bound⟩ := (mem_tupleUniverse whole tuple).mp formed
  obtain ⟨n, natural, included⟩ := all (lh tuple) finite tuple (seq_function_into sequence bound)
  exact ⟨n, natural, (mem_tupleUniverse (stages n) tuple).mpr ⟨sequence, finite, included⟩⟩

end OpenTuring.SetTheory.Recursion
