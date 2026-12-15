module
public import OpenTuring.SetTheory.Supported.BackAndForth

/-! The represented automorphism set of the actual path structure.
Every small closed partial isomorphism extends to an element of this set. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Collapse OpenTuring.SetTheory.Recursion

def automorphismDef : SetTheorySemisentence 4 :=
  f“pool books level graph. !partialIsoDef pool books level graph ∧
    !tokensDef (!domain.dfn graph) pool level ∧ !tokensDef (!range.dfn graph) pool level”

def automorphismsDef : SetTheorySemisentence 4 :=
  “out pool books level. ∀ graph, graph ∈ out ↔ !automorphismDef pool books level graph”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

structure Automorphism (pool books level graph : V) : Prop extends PartialIso pool books level graph where
  domain_eq : domain graph = tokens pool level
  range_eq : range graph = tokens pool level

theorem automorphism_iff (pool books level graph : V) : Automorphism pool books level graph ↔
    PartialIso pool books level graph ∧ domain graph = tokens pool level ∧ range graph = tokens pool level :=
  ⟨fun h => ⟨h.toPartialIso, h.domain_eq, h.range_eq⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem automorphism_defines :
    Defined (fun v : Fin 4 → V => Automorphism (v 0) (v 1) (v 2) (v 3)) automorphismDef :=
  .mk fun v => by
    simp [automorphismDef, partialIso_defines.iff, domain.defined.iff, range.defined.iff,
      tokensDef_defines.iff, automorphism_iff]

theorem automorphism_parameter_defined (pool books level : V) :
    ℒₛₑₜ-predicate[V] (Automorphism pool books level) := by
  let _ : ℒₛₑₜ-relation₄[V] (Automorphism : V → V → V → V → Prop) := automorphism_defines.to_definable
  exact Language.DefinableRel₄.comp (P := Automorphism)
    (Language.DefinableFunction.const pool) (Language.DefinableFunction.const books)
    (Language.DefinableFunction.const level) (Language.DefinableFunction.projection 0)

theorem Automorphism.function_on {pool books level graph : V} (auto : Automorphism pool books level graph) :
    graph ∈ tokens pool level ^ tokens pool level := by
  let _ := auto.function
  have h := IsFunction.mem_function graph
  rwa [auto.domain_eq, auto.range_eq] at h

noncomputable def automorphisms (pool books level : V) : V :=
  sep (tokens pool level ^ tokens pool level) (Automorphism pool books level)
    (automorphism_parameter_defined pool books level)

theorem mem_automorphisms (pool books level graph : V) :
    graph ∈ automorphisms pool books level ↔ Automorphism pool books level graph := by
  rw [automorphisms, mem_sep_iff]
  exact ⟨And.right, fun auto => ⟨auto.function_on, auto⟩⟩

theorem automorphisms_defines : ℒₛₑₜ-function₃[V] (automorphisms : V → V → V → V) via automorphismsDef :=
  .mk fun v => by
    simp [automorphismsDef, automorphism_defines.iff,
      mem_ext_iff (y := automorphisms (v 1) (v 2) (v 3)), mem_automorphisms]

theorem Automorphism.reverse {pool books level graph : V} (auto : Automorphism pool books level graph) :
    Automorphism pool books level (reverseGraph graph) :=
  ⟨auto.toPartialIso.reverse, by simpa only [domain_reverseGraph] using auto.range_eq,
    by simpa only [range_reverseGraph] using auto.domain_eq⟩

theorem PartialIso.graph_subset_pool {order : DefinableGlobalWellOrder V} {pool books level graph : V}
    (closed : ClosedPool order pool) (iso : PartialIso pool books level graph) : graph ⊆ pool := by
  let _ := iso.function
  intro p member
  obtain ⟨x, y, rfl⟩ := IsFunction.mem_eq_kpair member
  exact closed.orderedPair ((iso.source_type member).in_closedPool closed) ((iso.target_type member).in_closedPool closed)

theorem Automorphism.of_covers {pool books level graph : V} (iso : PartialIso pool books level graph)
    (covers : ∀ token, TokenAt pool level token → token ∈ domain graph ∧ token ∈ range graph) :
    Automorphism pool books level graph := by
  refine ⟨iso, ?_, ?_⟩
  · apply mem_ext_iff.mpr
    intro token
    exact ⟨fun member => (mem_tokens pool level token).mpr (iso.sourceClosed.1 token member),
      fun member => (covers token ((mem_tokens pool level token).mp member)).1⟩
  · apply mem_ext_iff.mpr
    intro token
    exact ⟨fun member => (mem_tokens pool level token).mpr (iso.targetClosed.1 token member),
      fun member => (covers token ((mem_tokens pool level token).mp member)).2⟩

theorem automorphism_extension_exists {order : DefinableGlobalWellOrder V} {pool books level seed : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (initialIn : seed ∈ pool)
    (initial : PartialIso pool books level seed) :
    ∃ graph ∈ automorphisms pool books level, seed ⊆ graph ∧ graph ⊆ pool := by
  obtain ⟨height, enumeration, collapse⟩ := order.ordinal_collapse pool
  have stages := BackAndForth.run_good closed index initialIn initial collapse
  obtain ⟨history, sequence, length, reads, _⟩ :=
    BackAndForth.run_history order pool books level seed (reverseGraph enumeration) height
  have chain : IncreasingHistory seed history := by
    refine ⟨sequence, ?_, ?_⟩
    · intro i iIn
      rw [reads i (length ▸ iIn)]
      exact (stages i (length ▸ iIn)).2.2.1
    · intro i iIn j jIn before
      rw [reads i (length ▸ iIn), reads j (length ▸ jIn)]
      exact (stages j (length ▸ jIn)).2.2.2.1 i before
  have finalIso : PartialIso pool books level (historyUnion seed history) :=
    partialIso_historyUnion initial chain (fun i iIn =>
      (reads i (length ▸ iIn)).symm ▸ (stages i (length ▸ iIn)).2.1)
  have enumerationInjection : Injective enumeration :=
    fun x y z first second => (collapse.reflects x y z z first second).1.mpr rfl
  let _ := IsFunction.of_mem (reverseGraph_function enumerationInjection)
  have total : Automorphism pool books level (historyUnion seed history) := by
    apply Automorphism.of_covers finalIso
    intro token typed
    obtain ⟨i, iIn, edge⟩ := exists_of_mem_function collapse.function token (typed.in_closedPool closed)
    have selected : value (reverseGraph enumeration) i = token := value_of_entry (reverseGraph_entry.mpr edge)
    have covers := (stages i iIn).2.2.2.2 (selected.symm ▸ typed)
    rw [selected] at covers
    have included := value_subset_historyUnion (seed := seed) sequence (length.symm ▸ iIn)
    rw [reads i iIn] at included
    exact ⟨domain_mono included _ covers.1, range_mono included _ covers.2⟩
  exact ⟨historyUnion seed history, (mem_automorphisms pool books level _).mpr total,
    seed_subset_historyUnion seed history, finalIso.graph_subset_pool closed⟩

theorem automorphism_extension_in_pool {order : DefinableGlobalWellOrder V} {pool outer books level seed : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (outerClosed : ClosedPool order outer)
    (poolIn : pool ∈ outer) (initialIn : seed ∈ pool) (initial : PartialIso pool books level seed) :
    ∃ graph ∈ automorphisms pool books level, graph ∈ outer ∧ seed ⊆ graph := by
  obtain ⟨graph, auto, includes, bounded⟩ := automorphism_extension_exists closed index initialIn initial
  exact ⟨graph, auto, outerClosed.subsets pool poolIn graph bounded, includes⟩

end OpenTuring.SetTheory.Supported
