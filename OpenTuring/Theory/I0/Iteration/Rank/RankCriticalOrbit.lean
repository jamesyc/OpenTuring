module
public import OpenTuring.SetTheory.Recursion.FoundationIteration
public import OpenTuring.SetTheory.Coding.DecodedElementarity
public import OpenTuring.SetTheory.Graphs.DefinableGraphs
public import OpenTuring.Theory.I0.Iteration.Rank.RankCriticalPoint
public import OpenTuring.Theory.I0.Iteration.Rank.RankGraphFunctions

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary restrictedGraph restrictedGraph_at at_iff_mem_kpair)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (a b : V) => a ∈ b)

structure CriticalOrbit (γ κ code s : V) : Prop where
  indexed : s ∈ γ ^ (ω : V)
  starts : znth s (0 : V) = κ
  follows : ∀ n ∈ (ω : V), At E code (znth s n) (znth s (SetTheory.succ n))
  increasing : ∀ n ∈ (ω : V), znth s n ∈ znth s (SetTheory.succ n)

/-- Iterate the critical point along the model's own ω. The entire
history belongs to the successor rank, even in a nonstandard ZF model. -/
theorem rank_critical_orbit (γ κ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (below : κ < γ) (changes : ¬At E code (κ : V) (κ : V))
    (fixed : ∀ a ∈ (κ : V), At E code a a) :
    ∃ s ∈ cumulativeLevel (γ.succ : V), CriticalOrbit (γ : V) (κ : V) code s := by
  let D := cumulativeLevel (γ.succ.succ : V)
  let W := cumulativeLevel (γ : V)
  have transitive : IsTransitive D := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  have enlarge : W ⊆ cumulativeLevel (γ.succ : V) := cumulativeLevel_mono (le_of_lt γ.lt_succ)
  let restricted := restrictedGraph code D
  letI : IsFunction restricted := IsFunction.of_mem (restricted_function coded)
  let next (a : V) := value restricted a
  have nextDef : ℒₛₑₜ-function₁[V] next := by unfold next; definability
  obtain ⟨f, reads, elementary⟩ := coded.decoded_elementary
  obtain ⟨heightIn, heightAt⟩ := rank_graph_fixes_height γ coded
  let height := rankElement γ (γ : V) heightIn
  have heightFixed : f height = height := Subtype.ext ((reads.at_iff height _).mp heightAt)
  let point (a : V) (small : a ∈ (γ : V)) := rankElement γ a (enlarge a (OpenTuring.SetTheory.Rank.ordinal_subset_level γ a small))
  have edge (a : V) (small : a ∈ (γ : V)) : At E code a (f (point a small)).val :=
    (reads.at_iff (point a small) _).mpr rfl
  have nextValue (a : V) (small : a ∈ (γ : V)) : next a = (f (point a small)).val := by
    have pair := (restrictedGraph_at code D a (f (point a small)).val).mpr
      ⟨(point a small).property, (f (point a small)).property, edge a small⟩
    exact value_of_entry ((at_iff_mem_kpair restricted a _).mp pair)
  have remains (a : V) (small : a ∈ (γ : V)) : next a ∈ (γ : V) := by
    have hit := (elementary.mem_iff (point a small) height).mp small
    change (f (point a small)).val ∈ (f height).val at hit
    rwa [heightFixed, ← nextValue a small] at hit
  have nextEdge (a : V) (small : a ∈ (γ : V)) : At E code a (next a) := (nextValue a small).symm ▸ edge a small
  have monotone (a b : V) (ha : a ∈ (γ : V)) (hb : b ∈ (γ : V)) (ab : a ∈ b) : next a ∈ next b :=
    (nextValue a ha).symm ▸ (nextValue b hb).symm ▸ (elementary.mem_iff (point a ha) (point b hb)).mp ab
  have starts : (κ : V) ∈ next (κ : V) := by
    let v := (IsOrdinal.of_mem (remains κ below)).toOrdinal
    rcases lt_trichotomy κ v with rise | equal | fall
    · exact rise
    · have same : (κ : V) = next (κ : V) := congrArg Ordinal.val equal
      have mapped := nextEdge κ below
      rw [← same] at mapped
      exact (changes mapped).elim
    · have stepFixed := fixed (next (κ : V)) fall
      have both := monotone (next (κ : V)) (κ : V) (remains κ below) below fall
      have eq := (reads.at_iff (point (next (κ : V)) (remains κ below)) _).mp stepFixed
      rw [nextValue _ (remains κ below), eq] at both
      exact (mem_irrefl _ both).elim
  obtain ⟨orbit, definable, zero, successor⟩ := OpenTuring.SetTheory.Recursion.definable_iteration (κ : V) next nextDef
  have inHeight : ∀ n ∈ (ω : V), orbit n ∈ (γ : V) := by
    let P (n : V) := orbit n ∈ (γ : V)
    have defP : ℒₛₑₜ-predicate[V] P := by unfold P; definability
    apply naturalNumber_induction P defP
    · change orbit (0 : V) ∈ (γ : V)
      rw [zero]
      exact below
    · intro n hn prior
      change orbit (SetTheory.succ n) ∈ (γ : V)
      rw [successor n hn]
      exact remains (orbit n) prior
  have grows : ∀ n ∈ (ω : V), orbit n ∈ orbit (SetTheory.succ n) := by
    let P (n : V) := orbit n ∈ orbit (SetTheory.succ n)
    have defP : ℒₛₑₜ-predicate[V] P := by unfold P; definability
    apply naturalNumber_induction P defP
    · change orbit (0 : V) ∈ orbit (SetTheory.succ 0)
      rw [successor _ zero_mem_ω, zero]
      exact starts
    · intro n hn prior
      change orbit n ∈ orbit (SetTheory.succ n) at prior
      rw [successor n hn] at prior
      change orbit (SetTheory.succ n) ∈ orbit (SetTheory.succ (SetTheory.succ n))
      rw [successor _ (ω_succ_closed hn), successor n hn]
      exact monotone _ _ (inHeight n hn) (remains _ (inHeight n hn)) prior
  let s := functionGraphOver (ω : V) orbit definable
  have function : s ∈ (γ : V) ^ (ω : V) := functionGraphOver_function _ _ _ _ inHeight
  have sequence : Seq s := ⟨IsFunction.of_mem function, ω, domain_eq_of_mem_function function, inferInstance⟩
  have read (n : V) (hn : n ∈ (ω : V)) : znth s n = orbit n :=
    sequence.znth_eq_of_mem ((functionGraphOver_apply _ _ _ n _).mpr ⟨hn, rfl⟩)
  refine ⟨s, ?_, function, (read _ zero_mem_ω).trans zero, fun n hn => ?_, fun n hn => ?_⟩
  · rw [OpenTuring.SetTheory.Rank.level_succ, mem_power_iff]
    intro p hp
    obtain ⟨n, hn, rfl⟩ := (mem_functionGraphOver _ _ _ _).mp hp
    exact pair_at_limit γ closed (naturals n hn) (OpenTuring.SetTheory.Rank.ordinal_subset_level γ _ (inHeight n hn))
  · rw [read n hn, read _ (ω_succ_closed hn), successor n hn]
    exact nextEdge _ (inHeight n hn)
  · rw [read n hn, read _ (ω_succ_closed hn)]
    exact grows n hn

end OpenTuring.Theory.I0.Iteration
