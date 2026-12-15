module
public import OpenTuring.SetTheory.Supported.DerivativeChains

/-! Restricting a represented level chain to any internal prefix leaves
all derivative actions in that prefix unchanged. Both the agreement proof
and the prefix length are internal to the host set model. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem derivativeChain_agrees {pool first second graph count : V}
    (natural : count ∈ (ω : V))
    (same : ∀ i ∈ succ count, znth first i = znth second i) :
    derivativeChain pool first graph count = derivativeChain pool second graph count := by
  have all : ∀ n ∈ (ω : V),
      (∀ i ∈ succ n, znth first i = znth second i) →
      derivativeChain pool first graph n = derivativeChain pool second graph n := by
    apply naturalNumber_induction
    · let _ := derivativeChain_parameter_defined pool first graph
      let _ := derivativeChain_parameter_defined pool second graph
      definability
    · intro _
      simp only [derivativeChain_zero]
    · intro n natural previous agreement
      rw [derivativeChain_succ pool first graph natural, derivativeChain_succ pool second graph natural,
        agreement (succ n) (mem_succ_self _),
        agreement n (mem_succ_iff.mpr (.inr (mem_succ_self _))),
        previous (fun i inside => agreement i (mem_succ_iff.mpr (.inr inside)))]
  exact all count natural same

theorem LevelChain.prefix_subset {pool levels count index : V}
    (chain : LevelChain pool levels count) (inside : index ∈ succ count) :
    succ index ⊆ lh levels := by
  have natural := IsTransitive.ω.transitive _ (ω_succ_closed chain.natural) _ inside
  let _ := IsOrdinal.nat natural
  let _ := IsOrdinal.nat chain.natural
  rw [chain.length]
  exact Ordinal.subset_succ_iff.mpr inside

theorem LevelChain.prefix_value {pool levels count index position : V}
    (chain : LevelChain pool levels count) (inside : index ∈ succ count)
    (positionIn : position ∈ succ index) :
    znth (levels ↾ (succ index)) position = znth levels position := by
  have natural := IsTransitive.ω.transitive _ (ω_succ_closed chain.natural) _ inside
  let _ := IsOrdinal.nat natural
  have subset := chain.prefix_subset inside
  exact (chain.sequence.restrict subset).znth_eq_of_mem
    (kpair_mem_restrict_iff.mpr ⟨chain.sequence.znth (subset position positionIn), positionIn⟩)

theorem LevelChain.prefix {pool levels count index : V}
    (chain : LevelChain pool levels count) (inside : index ∈ succ count) :
    LevelChain pool (levels ↾ (succ index)) index := by
  have natural := IsTransitive.ω.transitive _ (ω_succ_closed chain.natural) _ inside
  let _ := IsOrdinal.nat natural
  let _ := IsOrdinal.nat chain.natural
  have subset := chain.prefix_subset inside
  have included : succ index ⊆ succ count := chain.length ▸ subset
  refine ⟨chain.sequence.restrict subset, chain.sequence.lh_restrict subset, natural, ?_, ?_⟩
  · intro i member
    rw [chain.prefix_value inside member]
    exact chain.indices i (included i member)
  · intro i member
    have iNatural := IsTransitive.ω.transitive _ natural _ member
    let _ := IsOrdinal.nat iNatural
    have next : succ i ∈ succ index :=
      mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr member))
    rw [chain.prefix_value inside next, chain.prefix_value inside (mem_succ_iff.mpr (.inr member))]
    exact chain.descends i (chain.index_previous (included _ next))

theorem LevelChain.derivative_prefix {pool levels count index graph : V}
    (chain : LevelChain pool levels count) (inside : index ∈ succ count) :
    derivativeChain pool (levels ↾ (succ index)) graph index = derivativeChain pool levels graph index :=
  derivativeChain_agrees (IsTransitive.ω.transitive _ (ω_succ_closed chain.natural) _ inside)
    (fun _ member => chain.prefix_value inside member)

end OpenTuring.SetTheory.Supported
