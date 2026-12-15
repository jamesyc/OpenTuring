module
public import OpenTuring.SetTheory.Order.CardinalUnion
public import OpenTuring.SetTheory.Graphs.FunctionRestriction
public import OpenTuring.SetTheory.Graphs.FunctionImage
public import OpenTuring.SetTheory.Graphs.InjectionRetraction
public import OpenTuring.SetTheory.Graphs.CardinalInsertion
public import OpenTuring.SetTheory.Graphs.FiniteTupleSurjection

/-! Finite powers and finite tuple codes of an infinite internal ordinal
have cardinal at most that ordinal. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Coding.FormulaWords

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem infinite_ordinal_finitePower {k : V} (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k) :
    ∀ n ∈ (ω : V), (k ^ n) ≤# k := by
  apply naturalNumber_induction (P := fun n => (k ^ n) ≤# k)
  · definability
  · apply cardLE_of_definable (fun _ : V => (∅ : V)) (by definability)
    · exact fun _ _ => infinite ∅ empty_mem_ω
    · intro f hf g hg _
      apply function_ext hf hg
      intro x hx
      exact (not_mem_empty (by simpa only [zero_def] using hx)).elim
  · intro n _ previous
    obtain ⟨bound, boundFn, boundInj⟩ := previous
    let code (f : V) := (⟨value bound (f ↾ n), value f n⟩ₖ : V)
    have codeDef : ℒₛₑₜ-function₁[V] code := by unfold code; definability
    have prefixFunction {f : V} (fn : f ∈ k ^ SetTheory.succ n) : (f ↾ n) ∈ k ^ n :=
      restrict_function fn (by simp)
    have packed : (k ^ SetTheory.succ n) ≤# (k ×ˢ k) := by
      apply cardLE_of_definable code codeDef
      · intro f fn
        have first := (mem_of_mem_functions boundFn (function_value_entry boundFn (prefixFunction fn))).2
        have second := (mem_of_mem_functions fn (function_value_entry fn (mem_succ_self n))).2
        exact mem_prod_iff.mpr ⟨_, first, _, second, rfl⟩
      · intro f fn g gn same
        obtain ⟨first, last⟩ := kpair_inj same
        have prefixes : f ↾ n = g ↾ n := boundInj _ _ _
          (first ▸ function_value_entry boundFn (prefixFunction fn))
          (function_value_entry boundFn (prefixFunction gn))
        let _ := IsFunction.of_mem fn
        apply function_ext fn gn
        intro x hx y _ edge
        rcases mem_succ_iff.mp hx with atEnd | earlier
        · subst x
          have result : value g n = y := last.symm.trans (value_of_entry edge)
          exact result ▸ function_value_entry gn (mem_succ_self n)
        · exact (kpair_mem_restrict_iff.mp (prefixes ▸ kpair_mem_restrict_iff.mpr ⟨edge, earlier⟩)).1
    exact packed.trans (infinite_ordinal_square ordinal infinite).le

namespace DefinableGlobalWellOrder

variable (order : DefinableGlobalWellOrder V)

include order in
theorem repl_cardLE (f : V → V) (defined : ℒₛₑₜ-function₁[V] f) (A : V) :
    repl f defined A ≤# A := by
  rw [← range_functionGraphOver A f defined]
  exact order.range_cardLE_domain (functionGraphOver_function A (repl f defined A) f defined
    (fun x hx => (repl_spec _).mpr ⟨x, hx, rfl⟩))

include order in
theorem historySpace_cardLE {k : V} (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k) :
    historySpace (ω : V) k ≤# k := by
  unfold historySpace
  apply order.union_cardLE ordinal infinite
  · exact (order.repl_cardLE (fun n => k ^ n) (by definability) (ω : V)).trans
      (cardLE_of_subset infinite)
  · intro space inFamily
    obtain ⟨n, natural, rfl⟩ := (repl_spec _).mp inFamily
    exact infinite_ordinal_finitePower ordinal infinite n natural

include order in
theorem tupleUniverse_cardLE {k : V} (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k) :
    tupleUniverse k ≤# k := by
  rw [tupleUniverse_eq_histories]
  exact order.historySpace_cardLE ordinal infinite

include order in
theorem tupleUniverse_chart {k : V} (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k) :
    ∃ graph ∈ tupleUniverse k ^ k, range graph = tupleUniverse k := by
  have populated : IsNonempty (tupleUniverse k) := by
    refine ⟨∅, ?_⟩
    exact (mem_tupleUniverse k ∅).mpr ⟨seq_empty, by simp, by simp⟩
  exact surjection_of_cardLE populated (order.tupleUniverse_cardLE ordinal infinite)

include order in
theorem tupleUniverse_of_cardLE {S k : V} (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k)
    (bound : S ≤# k) : tupleUniverse S ≤# k := by
  let inhabited := insert (∅ : V) S
  have enlarged : inhabited ≤# k :=
    (cardLE_insert (a := (∅ : V)) (mem_irrefl k) bound).trans
      (ordinal_succ_cardEQ ordinal infinite).le
  obtain ⟨map, mapFn, mapOnto⟩ := surjection_of_cardLE
    (show IsNonempty inhabited from ⟨∅, by simp [inhabited]⟩) enlarged
  obtain ⟨tuplesFn, tuplesOnto⟩ := tupleMapGraph_spec mapFn mapOnto
  have tupleBound : tupleUniverse inhabited ≤# tupleUniverse k :=
    tuplesOnto ▸ order.range_cardLE_domain tuplesFn
  have included : tupleUniverse S ⊆ tupleUniverse inhabited := by
    intro t ht
    obtain ⟨seq, finite, entries⟩ := (mem_tupleUniverse S t).mp ht
    exact (mem_tupleUniverse inhabited t).mpr
      ⟨seq, finite, fun x hx => mem_insert.mpr (.inr (entries x hx))⟩
  exact (cardLE_of_subset included).trans
    (tupleBound.trans (order.tupleUniverse_cardLE ordinal infinite))

end DefinableGlobalWellOrder
end OpenTuring.SetTheory.Order
