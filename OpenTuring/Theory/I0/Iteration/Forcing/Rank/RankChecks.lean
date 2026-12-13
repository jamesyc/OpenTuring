module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankNames

@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono cumulativeLevel_defined mem_cumulativeLevel)
open OpenTuring.SetTheory.RankStage
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem check_step {x : V} (α : Ordinal V) (values : ∀ y ∈ x, checkName ∅ y ∈ cumulativeLevel α.val) :
    checkName ∅ x ∈ cumulativeLevel α.succ.succ.succ.succ.val := by
  rw [OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
  intro p hp
  obtain ⟨y,hy,rfl⟩ := (checkName_entries (∅ : V) x p).mp hp
  exact ordered_pair_rank α.succ (cumulativeLevel_mono α.lt_succ.le _ (values y hy))
    (by rw [OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]; exact empty_subset _)

/-- The growth from coding each check-name edge by a Kuratowski pair
takes only finitely many successors per step. At a limit, induction
at that limit itself bounds all the earlier checks. -/
theorem check_rank_bound (α θ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed θ) (below : α < θ) :
    ∃ β : Ordinal V, β < θ ∧ ∀ x ∈ cumulativeLevel α.val, checkName ∅ x ∈ cumulativeLevel β.val := by
  let P (a : V) := ∀ l : V, IsOrdinal l → (∀ b ∈ l, succ b ∈ l) → a ∈ l →
    ∃ b ∈ l, ∀ x ∈ cumulativeLevel a, checkName ∅ x ∈ cumulativeLevel b
  have d : ℒₛₑₜ-predicate[V] P := by
    have := checkName_definable (V := V) ∅
    have := cumulativeLevel_defined (V := V)
    unfold P
    definability
  have law : ∀ a : Ordinal V, P a.val := by
    apply transfinite_induction P d
    intro k prior l ol limit kl
    rcases OpenTuring.SetTheory.Rank.succ_or_closed k with ⟨a,rfl⟩ | cl
    · have small := ol.toIsTransitive.transitive _ kl a.val (mem_succ_self _)
      obtain ⟨b,hb,cover⟩ := prior a a.lt_succ l ol limit small
      let β := (ol.of_mem hb).toOrdinal
      refine ⟨β.succ.succ.succ.succ.val,limit _ (limit _ (limit _ (limit _ hb))),fun x hx => ?_⟩
      have sub : x ⊆ cumulativeLevel a.val := mem_power_iff.mp (OpenTuring.SetTheory.Rank.level_succ a ▸ hx)
      exact check_step β fun y hy => cover y (sub y hy)
    · refine ⟨k.val,kl,fun x hx => ?_⟩
      obtain ⟨a,ha,lower⟩ := (mem_cumulativeLevel k).mp hx
      let δ := (k.ordinal.of_mem ha).toOrdinal
      have closing (b : V) (hb : b ∈ k.val) : succ b ∈ k.val := cl (k.ordinal.of_mem hb).toOrdinal hb
      obtain ⟨b,hb,cover⟩ := prior δ ha k.val k.ordinal closing ha
      let β := (k.ordinal.of_mem hb).toOrdinal
      have inside := check_step β fun y hy => cover y (lower y hy)
      exact cumulativeLevel_mono (le_of_lt (cl _ (cl _ (cl _ (cl β hb))))) _ inside
  have limit (b : V) (hb : b ∈ θ.val) : succ b ∈ θ.val := closed (θ.ordinal.of_mem hb).toOrdinal hb
  obtain ⟨b,hb,cover⟩ := law α θ.val θ.ordinal limit below
  exact ⟨(θ.ordinal.of_mem hb).toOrdinal,hb,cover⟩

theorem check_in_limit (θ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed θ) {x : V}
    (inside : x ∈ cumulativeLevel θ.val) : checkName ∅ x ∈ cumulativeLevel θ.val := by
  obtain ⟨a,ha,sub⟩ := (mem_cumulativeLevel θ).mp inside
  let α := (θ.ordinal.of_mem ha).toOrdinal
  obtain ⟨β,hb,cover⟩ := check_rank_bound α θ closed ha
  exact cumulativeLevel_mono (le_of_lt (closed _ (closed _ (closed _ (closed β hb))))) _
    (check_step β fun y hy => cover y (sub y hy))

end OpenTuring.SetTheory.Forcing.RankForcing
