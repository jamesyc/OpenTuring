module
public import OpenTuring.SetTheory.Choice.OrdinalHistories

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.OrdinalChoice

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Choice

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A sequence of conditions, ordered by extension of their graphs,
is increasing above an initial condition. -/
@[expose] def ChainAbove (p s : V) : Prop :=
  ∀ i ∈ domain s, p ⊆ value s i ∧ ∀ j ∈ i, value s j ⊆ value s i

private theorem restrict_fn {P D s i : V} (fn : s ∈ P ^ D) (sub : i ⊆ D) :
    s ↾ i ∈ P ^ i := by
  letI := IsFunction.of_mem fn
  have rangeIn : range (s ↾ i) ⊆ P := by
    intro y hy
    obtain ⟨j,hit⟩ := mem_range_iff.mp hy
    exact (mem_of_mem_functions fn (kpair_mem_restrict_iff.mp hit).1).2
  have narrow := mem_function_of_mem_function_of_subset (IsFunction.mem_function (s ↾ i)) rangeIn
  simpa only [domain_restrict_eq,domain_eq_of_mem_function fn,inter_eq_right_of_subset sub] using narrow

private def MeetsAt (γ p D s i : V) : Prop :=
  i ∈ γ → p ⊆ value s i ∧ value s i ∈ value D i ∧ ∀ j ∈ i, value s j ⊆ value s i

private theorem meets_defined (γ p D s : V) : ℒₛₑₜ-predicate[V] (MeetsAt γ p D s) := by
  unfold MeetsAt
  definability

/-- History-dependent choice of length γ and closure for chains through γ
allow a single strengthening to meet any internal γ-sequence of dense open
sets. This is the fusion argument used for the final surjection forcing. -/
theorem meet_dense_sequence (γ : Ordinal V) {P p D : V} (start : p ∈ P)
    (dc : HistoryChoiceOn (γ : V) P)
    (closed : ∀ α : Ordinal V, α ≤ γ → ∀ s ∈ P ^ (α : V), ChainAbove p s →
      ∃ q ∈ P, p ⊆ q ∧ ∀ i ∈ (α : V), value s i ⊆ q)
    (dense : ∀ i ∈ (γ : V), ∀ t ∈ P, ∃ q ∈ P, t ⊆ q ∧ q ∈ value D i)
    (opened : ∀ i ∈ (γ : V), ∀ t ∈ value D i, ∀ q ∈ P, t ⊆ q → q ∈ value D i) :
    ∃ q ∈ P, p ⊆ q ∧ ∀ i ∈ (γ : V), q ∈ value D i := by
  let next (f q : V) := q ∈ P ∧ p ⊆ q ∧ q ∈ value D (domain f) ∧ ∀ j ∈ domain f, value f j ⊆ q
  let rel (f q : V) := next f q ∨ ((¬ ∃ s, next f s) ∧ q = p)
  have defined : ℒₛₑₜ-relation[V] rel := by unfold rel next; definability
  let R := boundedRelationGraph (historySpace (γ : V) P) P rel defined
  have total (i : V) (hi : i ∈ (γ : V)) (f : V) (fn : f ∈ P ^ i) :
      ∃ q ∈ P, OpenTuring.SetTheory.Coding.AssignmentCode.At (fun x y : V => x ∈ y) R f q := by
    have legal (q : V) (hq : q ∈ P) (h : rel f q) :=
      (at_iff_mem_kpair R f q).mpr (boundedRelationGraph_reads.mpr ⟨mem_historySpace.mpr ⟨i,hi,fn⟩,hq,h⟩)
    by_cases existsNext : ∃ q, next f q
    · obtain ⟨q,hit⟩ := existsNext
      exact ⟨q,hit.1,legal q hit.1 (.inl hit)⟩
    · exact ⟨p,start,legal p start (.inr ⟨existsNext,rfl⟩)⟩
  obtain ⟨s,fn,branch⟩ := dc R ⟨p,start⟩ total
  letI := IsFunction.of_mem fn
  have all : ∀ α : Ordinal V, MeetsAt (γ : V) p D s (α : V) := by
    apply transfinite_induction _ (meets_defined _ _ _ _)
    intro α previous hi
    have before : (α : V) ⊆ (γ : V) := γ.ordinal.toIsTransitive.transitive _ hi
    have ff := restrict_fn fn before
    letI := IsFunction.of_mem ff
    have read {j : V} (hj : j ∈ (α : V)) : value (s ↾ (α : V)) j = value s j :=
      value_of_entry (kpair_mem_restrict_iff.mpr ⟨function_value_entry fn (before j hj),hj⟩)
    have dom := domain_eq_of_mem_function ff
    have chain : ChainAbove p (s ↾ (α : V)) := by
      intro j hj
      have early : j ∈ (α : V) := dom ▸ hj
      have prior := previous (α.ordinal.of_mem early).toOrdinal early (before j early)
      rw [read early]
      exact ⟨prior.1,fun k hk => (read (α.ordinal.toIsTransitive.transitive j early k hk)).symm ▸ prior.2.2 k hk⟩
    obtain ⟨t,ht,above,larger⟩ := closed α (le_of_lt hi) _ ff chain
    obtain ⟨q,hq,more,meets⟩ := dense _ hi t ht
    have candidate : next (s ↾ (α : V)) q :=
      ⟨hq,subset_trans above more,dom.symm ▸ meets,fun j hj => subset_trans (larger j (dom ▸ hj)) more⟩
    have hit := branch (α : V) hi _ ((at_iff_mem_kpair _ _ _).mpr (function_value_entry fn hi))
    have actual := ((boundedRelationGraph_reads.mp ((at_iff_mem_kpair _ _ _).mp hit)).2.2.resolve_right
      fun h => h.1 ⟨q,candidate⟩)
    exact ⟨actual.2.1,by simpa only [dom] using actual.2.2.1,fun j hj => read hj ▸ actual.2.2.2 j (dom.symm ▸ hj)⟩
  have each (i : V) (hi : i ∈ (γ : V)) := all (γ.ordinal.of_mem hi).toOrdinal hi
  have chain : ChainAbove p s := fun i hi =>
    let h := each i (domain_eq_of_mem_function fn ▸ hi)
    ⟨h.1,h.2.2⟩
  obtain ⟨q,hq,base,above⟩ := closed γ le_rfl s fn chain
  exact ⟨q,hq,base,fun i hi => opened i hi _ (each i hi).2.1 q hq (above i hi)⟩

end OpenTuring.SetTheory.OrdinalChoice
