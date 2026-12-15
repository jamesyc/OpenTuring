module
public import OpenTuring.SetTheory.Recursion.FoundationSequences
public import OpenTuring.SetTheory.Order.DefinableInduction

/-! Internally finite chains for a definable partial inverse.  A chain is
stored with its terminal state first and its starting state last, so adding
one inverse step uses the existing set-coded sequence extension. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.FiniteInverseChains

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every transition from a state has the same target. -/
def Functional (relation : V → V → Prop) : Prop :=
  ∀ {state first second}, relation state first → relation state second → first = second

/-- A genuine graph sequence, indexed by a natural number of the model.
The terminal state occurs at index zero. -/
structure Chain (relation : V → V → Prop) (state depth graph : V) : Prop where
  finite : depth ∈ (ω : V)
  sequence : Seq graph
  length : lh graph = succ depth
  last : znth graph depth = state
  terminal : ∀ next, ¬relation (znth graph 0) next
  steps : ∀ i ∈ depth, relation (znth graph (succ i)) (znth graph i)

/-- The number of inverse steps in some internally finite terminating chain. -/
def HasDepth (relation : V → V → Prop) (state depth : V) : Prop :=
  ∃ graph, Chain relation state depth graph

theorem chain_iff (relation : V → V → Prop) (state depth graph : V) :
    Chain relation state depth graph ↔
      depth ∈ (ω : V) ∧ Seq graph ∧ lh graph = succ depth ∧
        znth graph depth = state ∧ (∀ next, ¬relation (znth graph 0) next) ∧
        ∀ i ∈ depth, relation (znth graph (succ i)) (znth graph i) :=
  ⟨fun h => ⟨h.finite,h.sequence,h.length,h.last,h.terminal,h.steps⟩,
   fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩⟩

theorem chain_defined {relation : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] relation) :
    ℒₛₑₜ-relation₃[V] (Chain relation) := by
  have form : ℒₛₑₜ-relation₃[V] (fun state depth graph =>
      depth ∈ (ω : V) ∧ Seq graph ∧ lh graph = succ depth ∧
        znth graph depth = state ∧ (∀ next, ¬relation (znth graph 0) next) ∧
        ∀ i ∈ depth, relation (znth graph (succ i)) (znth graph i)) := by
    let _ := defined
    definability
  exact form.of_iff fun v => chain_iff relation (v 0) (v 1) (v 2)

theorem hasDepth_defined {relation : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] relation) : ℒₛₑₜ-relation[V] (HasDepth relation) := by
  let _ := chain_defined defined
  unfold HasDepth
  definability

theorem natural_zero_mem_succ {depth : V} (finite : depth ∈ (ω : V)) :
    (0 : V) ∈ succ depth := by
  let _ := IsOrdinal.nat (ω_succ_closed finite)
  exact IsOrdinal.empty_mem_iff_nonempty.mpr ⟨depth,mem_succ_self depth⟩

theorem natural_cases {depth : V} (finite : depth ∈ (ω : V)) :
    depth = 0 ∨ ∃ previous ∈ (ω : V), depth = succ previous := by
  apply naturalNumber_induction (fun depth => depth = 0 ∨
    ∃ previous ∈ (ω : V), depth = succ previous) (by definability) _ _ depth finite
  · exact Or.inl rfl
  · intro previous natural _
    exact Or.inr ⟨previous,natural,rfl⟩

theorem Chain.zero {relation : V → V → Prop} {state : V}
    (terminal : ∀ next, ¬relation state next) :
    Chain relation state 0 ((∅ : V) ⁀' state) := by
  have sequence := seq_empty.seqCons state
  have last : znth ((∅ : V) ⁀' state) 0 = state :=
    sequence.znth_eq_of_mem (by simpa only [lh_empty,zero_def] using Seq.mem_seqCons (∅ : V) state)
  refine ⟨zero_mem_ω,sequence,by simp only [seq_empty.lh_seqCons,lh_empty,zero_def],last,?_,?_⟩
  · simpa only [last] using terminal
  · intro i impossible
    exact (not_mem_empty (by simpa only [zero_def] using impossible)).elim

theorem Chain.extend {relation : V → V → Prop} {state next depth graph : V}
    (chain : Chain relation next depth graph) (edge : relation state next) :
    Chain relation state (succ depth) (graph ⁀' state) := by
  have sequence := chain.sequence.seqCons state
  have old (i : V) (inside : i ∈ succ depth) : znth (graph ⁀' state) i = znth graph i :=
    sequence.znth_eq_of_mem ((Seq.mem_seqCons_iff_of_lt (chain.length.symm ▸ inside)).mpr
      (chain.sequence.znth (chain.length.symm ▸ inside)))
  have last : znth (graph ⁀' state) (succ depth) = state :=
    sequence.znth_eq_of_mem (chain.length ▸ Seq.mem_seqCons graph state)
  refine ⟨ω_succ_closed chain.finite,sequence,by rw [chain.sequence.lh_seqCons,chain.length],last,?_,?_⟩
  · rw [old 0 (natural_zero_mem_succ chain.finite)]
    exact chain.terminal
  · intro i inside
    rcases mem_succ_iff.mp inside with same | earlier
    · subst i
      rw [last,old depth (mem_succ_self depth),chain.last]
      exact edge
    · have natural := IsTransitive.ω.transitive depth chain.finite i earlier
      let _ := IsOrdinal.nat natural
      let _ := IsOrdinal.nat chain.finite
      have nextInside : succ i ∈ succ depth :=
        mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr earlier))
      rw [old (succ i) nextInside,old i (mem_succ_iff.mpr (.inr earlier))]
      exact chain.steps i earlier

theorem HasDepth.finite {relation : V → V → Prop} {state depth : V}
    (existsChain : HasDepth relation state depth) : depth ∈ (ω : V) :=
  existsChain.choose_spec.finite

theorem HasDepth.zero {relation : V → V → Prop} {state : V}
    (terminal : ∀ next, ¬relation state next) : HasDepth relation state 0 :=
  ⟨_,Chain.zero terminal⟩

theorem HasDepth.extend {relation : V → V → Prop} {state next depth : V}
    (existsChain : HasDepth relation next depth) (edge : relation state next) :
    HasDepth relation state (succ depth) := by
  obtain ⟨graph,chain⟩ := existsChain
  exact ⟨_,chain.extend edge⟩

end OpenTuring.SetTheory.Recursion.FiniteInverseChains
