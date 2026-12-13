module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingCriticalRegular
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankNameCoverage

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (definable_ordinal_selector)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defined cumulativeLevel_mono mem_cumulativeLevel)
open OpenTuring.SetTheory.OrdinalChoice OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Below a regular limit containing the forcing, each ground name
pool has rank below the limit. This bounds names for new elements,
including those with no checked ground representative. -/
theorem rankNames_small (μ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed μ) (regular : RegularLength μ.val)
    {Q : V} (qIn : Q ∈ cumulativeLevel μ.val) (α : Ordinal V) (small : α < μ) :
    rankNames Q α.val ∈ cumulativeLevel μ.val := by
  let P (a : V) := a ∈ μ.val → rankNames Q a ∈ cumulativeLevel μ.val
  have defP : ℒₛₑₜ-predicate[V] P := by
    have := rankNames_defined Q
    unfold P
    definability
  let rel (i b : V) := b ∈ μ.val ∧ rankNames Q i ×ˢ Q ⊆ cumulativeLevel b
  have dr : ℒₛₑₜ-relation[V] rel := by
    have := rankNames_defined Q
    have := cumulativeLevel_defined (V := V)
    unfold rel
    definability
  obtain ⟨F,defF,select⟩ := definable_ordinal_selector rel dr
  have all : ∀ a : Ordinal V, P a.val := by
    apply transfinite_induction P defP
    intro a before am
    have bound (i : V) (hi : i ∈ a.val) : rel i (F i) := by
      have im := μ.ordinal.toIsTransitive.transitive _ am _ hi
      obtain ⟨b,hb,sub⟩ := (mem_cumulativeLevel μ).mp (product_in_limit μ closed (before (a.ordinal.of_mem hi).toOrdinal hi im) qIn)
      exact ((select i).resolve_right (fun no => no.1 ⟨b,μ.ordinal.of_mem hb,hb,sub⟩)).2.1
    let f := functionGraphOver a.val F defF
    have ff : f ∈ μ.val ^ a.val := functionGraphOver_function _ _ _ _ fun i hi => (bound i hi).1
    obtain ⟨c,hc,caps⟩ := regular a.val am f ff
    let β := (μ.ordinal.of_mem hc).toOrdinal
    refine (mem_cumulativeLevel μ).mpr ⟨β.succ.val,closed β hc,fun x hx => ?_⟩
    obtain ⟨i,hi,sub⟩ := (mem_rankNames a).mp hx
    have low := caps _ (mem_range_of_kpair_mem ((functionGraphOver_apply a.val F defF i _).mpr ⟨hi,rfl⟩))
    rw [OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
    exact subset_trans sub (subset_trans (bound i hi).2 (cumulativeLevel_mono
      (show (μ.ordinal.of_mem (bound i hi).1).toOrdinal ≤ β from le_of_lt low)))
  exact all α small

/-- Full generic rank coverage by ground names below a regular limit
for arbitrary, possibly externally ill-founded ground models. -/
theorem generic_rank_small_name {Q order one : V}
    (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
    (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)
    (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)
    (μ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed μ) (regular : RegularLength μ.val)
    (qIn : Q ∈ cumulativeLevel μ.val) :
    letI := generic_extension_zf trans G refl topIn top
    ∀ x ∈ cumulativeLevel (check trans G refl one μ.val),
      ∃ a ∈ cumulativeLevel μ.val, (genericNameModel trans G refl).val a = x := by
  letI := generic_extension_zf trans G refl topIn top
  let N := genericNameModel trans G refl
  let j := checkEmbedding trans G refl topIn top
  intro x hx
  obtain ⟨c,hc,sub⟩ := (mem_cumulativeLevel (j.map_ordinal μ.val μ.ordinal).toOrdinal).mp hx
  obtain ⟨b,hb,rfl⟩ := (j.mem_image_iff c μ.val).mp hc
  let β := (μ.ordinal.of_mem hb).toOrdinal
  have found : x ∈ cumulativeLevel (j.toEmbedding β.succ.val) := by
    have eq := j.map_succ β.val
    change x ∈ cumulativeLevel (j.toEmbedding (SetTheory.succ β.val))
    rw [eq]
    change x ∈ cumulativeLevel (j.map_ordinal β.val β.ordinal).toOrdinal.succ.val
    rw [OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
    exact sub
  obtain ⟨a,ha,eq⟩ := (N.full_name _ x).mp ((rankNames_value trans G refl topIn top β.succ).symm ▸ found)
  exact ⟨a,(OpenTuring.SetTheory.Rank.level_transitive μ).transitive _ (rankNames_small μ closed regular qIn β.succ (closed β hb)) _ ha,eq⟩

end OpenTuring.SetTheory.Forcing.RankForcing
