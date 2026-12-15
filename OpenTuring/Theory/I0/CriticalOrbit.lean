module
public import OpenTuring.Theory.I0.OrdinalAction
public import OpenTuring.SetTheory.Recursion.FoundationSequences
public import OpenTuring.SetTheory.Recursion.FoundationGraphIteration
import OpenTuring.SetTheory.Recursion.FoundationOrbit

/-! The internal critical sequence of the ultrapower map. -/
@[expose] public section

open OpenTuring.OmegaInterpretation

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
  let next := value graph
  have nextDef : ℒₛₑₜ-function₁[V] next := by unfold next; definability
  have follows (a : V) (inside : a ∈ height) : MapAt X U a (next a) := by
    have lowerMem : a ∈ lower :=
      w.lowerLevel.symm ▸ OpenTuring.SetTheory.Rank.ordinal_subset_level w.heightOrdinal.toOrdinal a inside
    exact (w.restriction.map_iff lowerMem).mpr (value_edge w.restriction.1 lowerMem)
  have remains (a : V) (inside : a ∈ height) : next a ∈ height :=
    (w.ordinal_lt_iff (α := (IsOrdinal.of_mem (h := w.heightOrdinal) inside).toOrdinal)
      (β := w.heightOrdinal.toOrdinal) (follows a inside) w.fixesHeight).mp inside
  have monotone (a b : V) (ha : a ∈ height) (hb : b ∈ height) (ab : a ∈ b) :
      next a ∈ next b :=
    (w.ordinal_lt_iff (α := (IsOrdinal.of_mem (h := w.heightOrdinal) ha).toOrdinal)
      (β := (IsOrdinal.of_mem (h := w.heightOrdinal) hb).toOrdinal) (follows a ha) (follows b hb)).mp ab
  have first : κ ∈ next κ := by
    obtain ⟨a, _, rise, ord, image⟩ := w.critical_rises
    have same := (w.ordinal_image w.criticalOrdinal.toOrdinal).unique
      ⟨IsOrdinal.of_mem (h := w.heightOrdinal) (remains κ w.below), follows κ w.below⟩ ⟨ord, image⟩
    rwa [same]
  obtain ⟨s, fn, start, orbit⟩ :=
    OpenTuring.SetTheory.Recursion.boundedIncreasingOrbit next nextDef w.below remains monotone first
  have seq : Seq s := ⟨IsFunction.of_mem fn, ω, domain_eq_of_mem_function fn, inferInstance⟩
  refine ⟨s, seq, seq.lh_eq_of (domain_eq_of_mem_function fn), start, fun n hn => ?_⟩
  obtain ⟨inside, step, grows⟩ := orbit n hn
  exact ⟨inside, IsOrdinal.of_mem (h := w.heightOrdinal) inside, step.symm ▸ follows _ inside, grows⟩

end OpenTuring.Theory.I0
