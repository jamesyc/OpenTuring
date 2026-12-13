module
public import OpenTuring.Theory.I0.OrdinalAction
public import OpenTuring.SetTheory.Recursion.FoundationSequences
public import OpenTuring.SetTheory.Recursion.FoundationGraphIteration

/-! The internal critical sequence of the ultrapower map. -/
@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Recursion (sequenceFromFunction)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Rank

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

attribute [local irreducible] MapAt

/-- A single function graph records the critical orbit for every natural
number in the set model, including nonstandard natural numbers. -/
theorem Witness.critical_orbit {height κ lower X U graph : V} (w : Witness height κ lower X U graph) :
    ∃ s, Seq s ∧ lh s = (ω : V) ∧ znth s 0 = κ ∧
      ∀ n ∈ (ω : V), znth s n ∈ height ∧ IsOrdinal (znth s n) ∧
        MapAt X U (znth s n) (znth s (SetTheory.succ n)) ∧ znth s n ∈ znth s (SetTheory.succ n) := by
  let f := iterateGraph graph κ
  have fDef := iterateGraph_definable graph κ
  have start : f 0 = κ := iterateGraph_zero graph κ
  have step (n : V) (hn : n ∈ (ω : V)) : f (SetTheory.succ n) = value graph (f n) :=
    iterateGraph_succ graph κ n hn
  have follows (n : V) (natural : n ∈ (ω : V)) (inside : f n ∈ height) :
      MapAt X U (f n) (f (SetTheory.succ n)) := by
    have lowerMem : f n ∈ lower :=
      w.lowerLevel.symm ▸ OpenTuring.SetTheory.Rank.ordinal_subset_level w.heightOrdinal.toOrdinal (f n) inside
    rw [step n natural]
    exact (w.restriction.map_iff lowerMem).mpr (value_edge w.restriction.1 lowerMem)
  have bounded : ∀ n ∈ (ω : V), f n ∈ height := by
    apply naturalNumber_induction (P := fun n => f n ∈ height) (by definability)
    · exact start.symm ▸ w.below
    · intro n hn ih
      let ord := (IsOrdinal.of_mem (α := height) (h := w.heightOrdinal) ih).toOrdinal
      exact (w.ordinal_lt_iff (α := ord) (β := w.heightOrdinal.toOrdinal)
        (follows n hn ih) w.fixesHeight).mp ih
  have rising : ∀ n ∈ (ω : V), f n ∈ f (SetTheory.succ n) := by
    apply naturalNumber_induction (P := fun n => f n ∈ f (SetTheory.succ n)) (by definability)
    · obtain ⟨a, _, rise, aOrdinal, image⟩ := w.critical_rises
      have unique := w.ordinal_image w.criticalOrdinal.toOrdinal
      have other : MapAt X U κ (f (SetTheory.succ 0)) := start ▸ follows 0 zero_mem_ω (bounded 0 zero_mem_ω)
      have ord (n : V) (hn : n ∈ (ω : V)) : IsOrdinal (f n) :=
        IsOrdinal.of_mem (h := w.heightOrdinal) (bounded n hn)
      have eq := unique.unique ⟨ord _ (ω_succ_closed zero_mem_ω), other⟩ ⟨aOrdinal, image⟩
      rwa [start, eq]
    · intro n hn ih
      let first := (IsOrdinal.of_mem (h := w.heightOrdinal) (bounded n hn)).toOrdinal
      let second := (IsOrdinal.of_mem (h := w.heightOrdinal) (bounded _ (ω_succ_closed hn))).toOrdinal
      exact (w.ordinal_lt_iff (α := first) (β := second) (follows n hn (bounded n hn))
        (follows _ (ω_succ_closed hn) (bounded _ (ω_succ_closed hn)))).mp ih
  obtain ⟨s, seq, length, values⟩ := sequenceFromFunction (IsOrdinal.ω (V := V)) f fDef
  refine ⟨s, seq, length, (values 0 zero_mem_ω).trans start, ?_⟩
  intro n hn
  rw [values n hn, values _ (ω_succ_closed hn)]
  exact ⟨bounded n hn, IsOrdinal.of_mem (h := w.heightOrdinal) (bounded n hn),
    follows n hn (bounded n hn), rising n hn⟩

end OpenTuring.Theory.I0
