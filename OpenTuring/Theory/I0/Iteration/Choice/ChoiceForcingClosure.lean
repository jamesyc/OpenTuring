module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingDistributive
public import OpenTuring.SetTheory.Choice.HistorySurjection

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.OrdinalChoice
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Choice

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- With cofinality above γ, the partial surjection forcing is closed
through γ. The proof handles the empty chain above a prescribed condition. -/
theorem surjection_chain_closed {θ γ : Ordinal V} {X p : V}
    (bounded : ∀ α : Ordinal V, α ≤ γ → ∀ f ∈ (θ : V) ^ (α : V), ∃ β ∈ (θ : V), range f ⊆ β)
    (hp : p ∈ historySpace (θ : V) X) (α : Ordinal V) (le : α ≤ γ) {s : V}
    (fn : s ∈ historySpace (θ : V) X ^ (α : V)) (chain : ChainAbove p s) :
    ∃ q ∈ historySpace (θ : V) X, p ⊆ q ∧ ∀ i ∈ (α : V), value s i ⊆ q := by
  let F := insert p (range s)
  have cond (q : V) (hq : q ∈ F) : q ∈ historySpace (θ : V) X := by
    rcases mem_insert.mp hq with rfl | ran
    · exact hp
    · exact range_subset_of_mem_function fn q ran
  have below (q : V) (hq : q ∈ F) : domain q ∈ (θ : V) := by
    obtain ⟨n,hn,f⟩ := mem_historySpace.mp (cond q hq)
    exact (domain_eq_of_mem_function f).symm ▸ hn
  let length (i : V) := domain (value s i)
  have defL : ℒₛₑₜ-function₁[V] length := by unfold length; definability
  let lens := functionGraphOver (α : V) length defL
  have entry (i : V) (hi : i ∈ (α : V)) := function_value_entry fn hi
  have among (i : V) (hi : i ∈ (α : V)) : value s i ∈ F :=
    mem_insert.mpr (.inr (mem_range_of_kpair_mem (entry i hi)))
  have typed : lens ∈ (θ : V) ^ (α : V) :=
    functionGraphOver_function _ _ _ _ fun i hi => below _ (among i hi)
  obtain ⟨β,hβ,span⟩ := bounded α le lens typed
  let b := (θ.ordinal.of_mem hβ).toOrdinal
  let d := (θ.ordinal.of_mem (below p (mem_insert.mpr (.inl rfl)))).toOrdinal
  let δ := max b d
  have cap : δ < θ := max_lt (show (θ.ordinal.of_mem hβ).toOrdinal < θ from hβ)
    (show (θ.ordinal.of_mem (below p (mem_insert.mpr (.inl rfl)))).toOrdinal < θ from below p (mem_insert.mpr (.inl rfl)))
  have baseLen : domain p ⊆ (δ : V) := le_max_right b d
  have allLen {q : V} (hq : q ∈ F) : domain q ⊆ (δ : V) := by
    rcases mem_insert.mp hq with rfl | ran
    · exact baseLen
    · obtain ⟨i,hit⟩ := mem_range_iff.mp ran
      have hi := (mem_of_mem_functions fn hit).1
      letI := IsFunction.of_mem fn
      have atI : q = value s i := (value_of_entry hit).symm
      have l : length i ∈ range lens := mem_range_of_kpair_mem ((functionGraphOver_apply _ _ _ i _).mpr ⟨hi,rfl⟩)
      have small : domain q ∈ β := atI.symm ▸ span _ l
      exact subset_trans ((θ.ordinal.of_mem hβ).toIsTransitive.transitive _ small)
        (show β ⊆ (δ : V) from le_max_left b d)
  let S := repl domain (by definability) F
  have limits : ∀ n ∈ S, IsOrdinal n := by
    intro n hn
    obtain ⟨q,hq,rfl⟩ := (repl_spec _).mp hn
    exact θ.ordinal.of_mem (below q hq)
  have supOrd := IsOrdinal.sUnion limits
  have supSmall : supOrd.toOrdinal ≤ δ := by
    intro z hz
    obtain ⟨n,hn,inside⟩ := mem_sUnion_iff.mp hz
    obtain ⟨q,hq,rfl⟩ := (repl_spec _).mp hn
    exact allLen hq z inside
  letI := IsFunction.of_mem fn
  have old (i : V) (hi : i ∈ (α : V)) := chain i ((domain_eq_of_mem_function fn).symm ▸ hi)
  have chain' {f g : V} (hf : f ∈ F) (hg : g ∈ F) : f ⊆ g ∨ g ⊆ f := by
    rcases mem_insert.mp hf with rfl | fr <;> rcases mem_insert.mp hg with rfl | gr
    · exact .inl (subset_refl _)
    · obtain ⟨i,hit⟩ := mem_range_iff.mp gr
      exact .inl (value_of_entry hit ▸ (old i (mem_of_mem_functions fn hit).1).1)
    · obtain ⟨i,hit⟩ := mem_range_iff.mp fr
      exact .inr (value_of_entry hit ▸ (old i (mem_of_mem_functions fn hit).1).1)
    · obtain ⟨i,atI⟩ := mem_range_iff.mp fr
      obtain ⟨j,atJ⟩ := mem_range_iff.mp gr
      have hi := (mem_of_mem_functions fn atI).1
      have hj := (mem_of_mem_functions fn atJ).1
      rw [← value_of_entry atI,← value_of_entry atJ]
      rcases lt_trichotomy (α.ordinal.of_mem hi).toOrdinal (α.ordinal.of_mem hj).toOrdinal with lt | eq | gt
      · exact .inl ((old j hj).2 i lt)
      · have same : i = j := congrArg Ordinal.val eq
        exact .inl (same ▸ subset_refl _)
      · exact .inr ((old i hi).2 j gt)
  have directed (f : V) (hf : f ∈ F) (g : V) (hg : g ∈ F) : ∃ q ∈ F, f ⊆ q ∧ g ⊆ q := by
    rcases chain' hf hg with h | h
    · exact ⟨g,hg,h,subset_refl _⟩
    · exact ⟨f,hf,subset_refl _,h⟩
  obtain ⟨condition,all⟩ := Choice.union_surjection_condition cond directed (lt_of_le_of_lt supSmall cap)
  exact ⟨_,condition,all p (mem_insert.mpr (.inl rfl)),fun i hi => all _ (among i hi)⟩

end OpenTuring.SetTheory.OrdinalChoice
