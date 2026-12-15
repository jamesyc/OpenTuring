module
public import OpenTuring.SetTheory.Supported.TwoSidedExtension
public import OpenTuring.SetTheory.Supported.HistoryUnions
public import OpenTuring.SetTheory.Recursion.FoundationFunctionHistory

/-! Internal back-and-forth along the actual well-order of the pool.
Proper history unions stay in the pool by predecessor range bounds;
the recursion and its invariant use internal ordinal induction. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported.BackAndForth

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.SetTheory.Replacement
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Collapse OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def Step (pool books level seed inverse history next : V) : Prop :=
  next ∈ pool ∧ PartialIso pool books level next ∧ historyUnion seed history ⊆ next ∧
    (TokenAt pool level (value inverse (lh history)) →
      value inverse (lh history) ∈ domain next ∧ value inverse (lh history) ∈ range next)

theorem step_defined (pool books level seed inverse : V) :
    ℒₛₑₜ-relation[V] (Step pool books level seed inverse) := by
  let _ := partialIso_parameter_defined pool books level
  let _ := tokenAt_defined (V := V)
  let _ := historyUnion_defined (V := V)
  unfold Step
  definability

noncomputable def step (order : DefinableGlobalWellOrder V) (pool books level seed inverse : V) : V → V :=
  order.select (Step pool books level seed inverse) (step_defined pool books level seed inverse)

theorem step_function_defined (order : DefinableGlobalWellOrder V) (pool books level seed inverse : V) :
    ℒₛₑₜ-function₁[V] (step order pool books level seed inverse) :=
  order.select_defined (step_defined pool books level seed inverse)

noncomputable def run (order : DefinableGlobalWellOrder V) (pool books level seed inverse index : V) : V :=
  transfiniteRec (step order pool books level seed inverse) (step_function_defined order pool books level seed inverse) index

theorem run_defined (order : DefinableGlobalWellOrder V) (pool books level seed inverse : V) :
    ℒₛₑₜ-function₁[V] (run order pool books level seed inverse) :=
  transfiniteRec_definable (step_function_defined order pool books level seed inverse)

theorem run_history (order : DefinableGlobalWellOrder V) (pool books level seed inverse : V) (a : Ordinal V) :
    ∃ history, Seq history ∧ lh history = (a : V) ∧
      (∀ b ∈ (a : V), znth history b = run order pool books level seed inverse b) ∧
      run order pool books level seed inverse (a : V) = step order pool books level seed inverse history :=
  transfiniteRec_history (step order pool books level seed inverse) (step_function_defined order pool books level seed inverse) a

def StageProperty (pool books level seed inverse : V) (values : V → V) (index : V) : Prop :=
  values index ∈ pool ∧ PartialIso pool books level (values index) ∧ seed ⊆ values index ∧
    (∀ before ∈ index, values before ⊆ values index) ∧
    (TokenAt pool level (value inverse index) → value inverse index ∈ domain (values index) ∧
      value inverse index ∈ range (values index))

theorem run_good {order : DefinableGlobalWellOrder V} {pool books level seed enumeration : V}
    {height : Ordinal V} (closed : ClosedPool order pool) (indexIn : level ∈ pool)
    (initialIn : seed ∈ pool) (initial : PartialIso pool books level seed)
    (collapse : MostowskiCollapse pool order.relation (height : V) enumeration) :
    ∀ a ∈ (height : V), StageProperty pool books level seed (reverseGraph enumeration)
      (run order pool books level seed (reverseGraph enumeration)) a := by
  let values := run order pool books level seed (reverseGraph enumeration)
  let P (a : V) := a ∈ (height : V) → StageProperty pool books level seed (reverseGraph enumeration) values a
  have defined : ℒₛₑₜ-predicate[V] P := by
    let _ := partialIso_parameter_defined pool books level
    let _ := tokenAt_defined (V := V)
    let _ : ℒₛₑₜ-function₁[V] values := run_defined order pool books level seed (reverseGraph enumeration)
    unfold P StageProperty
    definability
  have all : ∀ a : Ordinal V, P (a : V) := by
    apply transfinite_induction P defined
    intro a previous aIn
    have prior (b : V) (bIn : b ∈ (a : V)) : StageProperty pool books level seed (reverseGraph enumeration) values b :=
      previous (a.ordinal.of_mem bIn).toOrdinal bIn (height.ordinal.transitive (a : V) aIn b bIn)
    obtain ⟨vertex, atIndex⟩ := mem_range_iff.mp (collapse.onto.symm ▸ aIn)
    obtain ⟨history, sequence, length, reads, computes⟩ := run_history order pool books level seed (reverseGraph enumeration) a
    have chain : IncreasingHistory seed history := by
      refine ⟨sequence, ?_, ?_⟩
      · intro i iIn
        rw [reads i (length ▸ iIn)]
        exact (prior i (length ▸ iIn)).2.2.1
      · intro i iIn j jIn earlier
        rw [reads i (length ▸ iIn), reads j (length ▸ jIn)]
        exact (prior j (length ▸ jIn)).2.2.2.1 i earlier
    have currentIso : PartialIso pool books level (historyUnion seed history) :=
      partialIso_historyUnion initial chain (fun i iIn =>
        (reads i (length ▸ iIn)).symm ▸ (prior i (length ▸ iIn)).2.1)
    have currentIn : historyUnion seed history ∈ pool :=
      historyUnion_in_pool closed initialIn collapse atIndex sequence length
        (fun i iIn => (reads i iIn).symm ▸ (prior i iIn).1)
    have possible : ∃ next, Step pool books level seed (reverseGraph enumeration) history next := by
      by_cases typed : TokenAt pool level (value (reverseGraph enumeration) (lh history))
      · obtain ⟨next, nextIn, nextIso, includes, covers⟩ :=
          partialIso_twoSided_extension closed indexIn currentIn currentIso typed
        exact ⟨next, nextIn, nextIso, includes, fun _ => covers⟩
      · exact ⟨historyUnion seed history, currentIn, currentIso, subset_refl _, fun impossible => (typed impossible).elim⟩
    have chosen := order.select_spec (step_defined pool books level seed (reverseGraph enumeration)) history possible
    change Step pool books level seed (reverseGraph enumeration) history
      (step order pool books level seed (reverseGraph enumeration) history) at chosen
    rw [← computes] at chosen
    change StageProperty pool books level seed (reverseGraph enumeration) values (a : V)
    refine ⟨chosen.1, chosen.2.1, subset_trans (seed_subset_historyUnion seed history) chosen.2.2.1, ?_, ?_⟩
    · intro b bIn
      have included := subset_trans (value_subset_historyUnion sequence (length.symm ▸ bIn)) chosen.2.2.1
      rwa [reads b bIn] at included
    · simpa only [length] using chosen.2.2.2
  exact fun a aIn => all (height.ordinal.of_mem aIn).toOrdinal aIn

end OpenTuring.SetTheory.Supported.BackAndForth
