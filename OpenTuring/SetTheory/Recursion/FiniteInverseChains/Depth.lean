module
public import OpenTuring.SetTheory.Recursion.FiniteInverseChains.Termination

/-! Functionality makes an internally finite inverse depth unique.  The
canonical depth function is definable and its successor law follows from
actual terminating chains. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.FiniteInverseChains

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem hasDepth_zero_iff {relation : V → V → Prop} {state : V} :
    HasDepth relation state 0 ↔ ∀ next, ¬relation state next := by
  constructor
  · rintro ⟨graph,chain⟩
    simpa only [chain.last] using chain.terminal
  · exact HasDepth.zero

theorem Chain.predecessor {relation : V → V → Prop} {state count graph : V}
    (chain : Chain relation state (succ count) graph) :
    relation state (znth graph count) ∧
      Chain relation (znth graph count) count (graph ↾ (succ count)) := by
  have finite := IsTransitive.ω.transitive _ chain.finite _ (mem_succ_self count)
  let _ := IsOrdinal.nat finite
  let _ := IsOrdinal.nat (ω_succ_closed finite)
  have included : succ count ⊆ lh graph := by
    rw [chain.length]
    intro i inside
    exact mem_succ_iff.mpr (Or.inr inside)
  have sequence := chain.sequence.restrict included
  have reads (i : V) (inside : i ∈ succ count) : znth (graph ↾ (succ count)) i = znth graph i :=
    sequence.znth_eq_of_mem (kpair_mem_restrict_iff.mpr
      ⟨chain.sequence.znth (included i inside),inside⟩)
  refine ⟨?_,finite,sequence,chain.sequence.lh_restrict included,reads count (mem_succ_self _),?_,?_⟩
  · simpa only [chain.last] using chain.steps count (mem_succ_self count)
  · rw [reads 0 (natural_zero_mem_succ finite)]
    exact chain.terminal
  · intro i before
    have natural := IsTransitive.ω.transitive count finite i before
    let _ := IsOrdinal.nat natural
    have nextInside : succ i ∈ succ count :=
      mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr before))
    rw [reads (succ i) nextInside,reads i (mem_succ_iff.mpr (.inr before))]
    exact chain.steps i (mem_succ_iff.mpr (.inr before))

theorem HasDepth.predecessor {relation : V → V → Prop} {state count : V}
    (existsChain : HasDepth relation state (succ count)) :
    ∃ next, relation state next ∧ HasDepth relation next count := by
  obtain ⟨graph,chain⟩ := existsChain
  exact ⟨_,chain.predecessor.1,_,chain.predecessor.2⟩

theorem HasDepth.unique {relation : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] relation) (functional : Functional relation)
    {state first second : V} (one : HasDepth relation state first) (two : HasDepth relation state second) :
    first = second := by
  let _ := hasDepth_defined defined
  have all : ∀ count ∈ (ω : V), ∀ state other,
      HasDepth relation state count → HasDepth relation state other → count = other := by
    refine naturalNumber_induction (fun count => ∀ state other,
      HasDepth relation state count → HasDepth relation state other → count = other)
      (by definability) ?_ ?_
    · intro state other zero later
      rcases natural_cases later.finite with same | ⟨previous,_,same⟩
      · exact same.symm
      · rw [same] at later
        obtain ⟨next,edge,_⟩ := later.predecessor
        exact ((hasDepth_zero_iff.mp zero) next edge).elim
    · intro count _ prior state other firstChain secondChain
      obtain ⟨firstNext,firstEdge,firstPrefix⟩ := firstChain.predecessor
      rcases natural_cases secondChain.finite with same | ⟨previous,_,same⟩
      · rw [same] at secondChain
        exact ((hasDepth_zero_iff.mp secondChain) firstNext firstEdge).elim
      · rw [same] at secondChain
        obtain ⟨secondNext,secondEdge,secondPrefix⟩ := secondChain.predecessor
        have targetSame := functional firstEdge secondEdge
        have lengths := prior firstNext previous firstPrefix (targetSame.symm ▸ secondPrefix)
        exact (congrArg succ lengths).trans same.symm
  exact all first one.finite state second one two

noncomputable def depth (relation : V → V → Prop) (state : V) : V := by
  classical
  exact if chain : ∃ count, HasDepth relation state count then Classical.choose chain else 0

theorem depth_spec {relation : V → V → Prop} {state : V}
    (terminating : ∃ count, HasDepth relation state count) :
    HasDepth relation state (depth relation state) := by
  classical
  simpa only [depth,dite_eq_left terminating] using Classical.choose_spec terminating

theorem depth_finite (relation : V → V → Prop) (state : V) : depth relation state ∈ (ω : V) := by
  classical
  by_cases terminating : ∃ count, HasDepth relation state count
  · exact (depth_spec terminating).finite
  · simp only [depth,dite_eq_right terminating,zero_mem_ω]

theorem depth_eq_iff {relation : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] relation) (functional : Functional relation) (state count : V) :
    count = depth relation state ↔ HasDepth relation state count ∨
      (¬(∃ n, HasDepth relation state n) ∧ count = 0) := by
  classical
  by_cases terminating : ∃ n, HasDepth relation state n
  · constructor
    · rintro rfl
      exact Or.inl (depth_spec terminating)
    · intro alternative
      rcases alternative with chain | ⟨missing,_⟩
      · exact chain.unique defined functional (depth_spec terminating)
      · exact (missing terminating).elim
  · simp only [depth,dite_eq_right terminating]
    exact ⟨fun same => Or.inr ⟨terminating,same⟩,
      fun alternative => alternative.elim (fun chain => (terminating ⟨count,chain⟩).elim) And.right⟩

theorem depth_defined {relation : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] relation) (functional : Functional relation) :
    ℒₛₑₜ-function₁[V] (depth relation) := by
  let _ := hasDepth_defined defined
  have graph : ℒₛₑₜ-relation[V] (fun output state => HasDepth relation state output ∨
      (¬(∃ count, HasDepth relation state count) ∧ output = 0)) := by definability
  exact graph.of_iff fun v => depth_eq_iff defined functional (v 1) (v 0)

theorem depth_of_chain {relation : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] relation) (functional : Functional relation)
    {state count : V} (chain : HasDepth relation state count) : depth relation state = count :=
  (depth_spec ⟨count,chain⟩).unique defined functional chain

theorem depth_terminal {relation : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] relation) (functional : Functional relation)
    {state : V} (terminal : ∀ next, ¬relation state next) : depth relation state = 0 :=
  depth_of_chain defined functional (HasDepth.zero terminal)

theorem depth_succ {relation : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] relation) (functional : Functional relation)
    {state next : V} (edge : relation state next)
    (terminating : ∃ count, HasDepth relation next count) :
    depth relation state = succ (depth relation next) :=
  depth_of_chain defined functional ((depth_spec terminating).extend edge)

end OpenTuring.SetTheory.Recursion.FiniteInverseChains
