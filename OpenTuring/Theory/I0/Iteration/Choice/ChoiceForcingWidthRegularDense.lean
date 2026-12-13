module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingDecisions
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingLevyProjection
public import OpenTuring.SetTheory.Forcing.DecidedSubsets
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularHull

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.OrdinalChoice OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Graphs (pair_components_in)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem small_coordinates {γ Y q : V} (σ : Ordinal V) (zero : (0 : V) ∈ γ)
    (hq : q ∈ levy γ Y) (small : q ∈ cumulativeLevel σ.val) :
    q ∈ levy γ (cumulativeLevel σ.val) := by
  obtain ⟨typed,fn,_⟩ := mem_levy.mp hq
  letI := fn
  have tr := OpenTuring.SetTheory.Rank.level_transitive σ
  have dom : domain q ⊆ γ ×ˢ cumulativeLevel σ.val := by
    intro k hk
    obtain ⟨y,edge⟩ := mem_domain_iff.mp hk
    obtain ⟨i,hi,x,_,rfl⟩ := mem_prod_iff.mp (kpair_mem_iff.mp (typed _ edge)).1
    exact kpair_mem_iff.mpr ⟨hi,(pair_components_in tr (pair_components_in tr (tr.transitive _ small _ edge)).1).2⟩
  exact IsFunction.restrict_eq_self q _ dom ▸ levy_restrict (X := cumulativeLevel σ.val) zero hq

/-- For each graph name, the same ordinal bounds the positive alternatives
densely at every index below a fixed ground ordinal. -/
theorem levy_bounded_decisions (γ δ a : Ordinal V) (low : γ < δ) (index : a < δ)
    (nat : (ω : V) ⊆ γ.val) (lim : OpenTuring.SetTheory.Rank.SuccClosed γ) (reg : RegularLength γ.val)
    (dc : ∀ i : Ordinal V, i < γ → HistoryChoice i.val)
    (big : Iteration.Inaccessible δ.val) (closed : OpenTuring.SetTheory.Rank.SuccClosed δ) (r : V) :
    let Q := levy γ.val (cumulativeLevel δ.val)
    ∃ σ ∈ δ.val, ∀ i ∈ a.val, ∀ p ∈ Q, ∃ t ∈ Q, p ⊆ t ∧
      ((∃ y ∈ σ, Supports Q r (⟨i,y⟩ₖ : V) t) ∨
        ∀ u ∈ Q, t ⊆ u → ∀ y ∈ δ.val, ¬Supports Q r (⟨i,y⟩ₖ : V) u) := by
  let Q := levy γ.val (cumulativeLevel δ.val)
  let R (z w : V) := ∃ i p y u : V, z = ⟨i,p⟩ₖ ∧ w = ⟨y,u⟩ₖ ∧
    y ∈ δ.val ∧ u ∈ Q ∧ p ⊆ u ∧ Supports Q r (⟨i,y⟩ₖ : V) u
  have dR : ℒₛₑₜ-relation[V] R := by unfold R Supports; definability
  have zero : (0 : V) ∈ γ.val := nat _ empty_mem_ω
  obtain ⟨σ,gt,lt,σlim,short,reflects⟩ := witness_hull γ δ (max γ a) low (max_lt low index)
    zero lim reg big closed R dR
  have gσ : γ < σ := lt_of_le_of_lt (le_max_left ..) gt
  have aσ : a < σ := lt_of_le_of_lt (le_max_right ..) gt
  refine ⟨σ.val,lt,fun i hi p hp => ?_⟩
  let ps := p ↾ (γ.val ×ˢ cumulativeLevel σ.val)
  have psSmall : ps ∈ levy γ.val (cumulativeLevel σ.val) := levy_restrict zero hp
  have psRank := levy_condition_in_rank_of_short_bounds γ σ gσ σlim short psSmall
  have psSub : ps ⊆ p := fun _ hz => (mem_restrict_iff.mp hz).1
  by_cases possible : ∃ y ∈ δ.val, ∃ u ∈ Q, ps ⊆ u ∧ Supports Q r (⟨i,y⟩ₖ : V) u
  · obtain ⟨y,hy,u,hu,superset,supports⟩ := possible
    have uRank := levy_condition_in_critical_rank γ δ low closed (inaccessible_regular δ big) hu
    have zRank := RelativeHierarchy.pair_at_limit σ σlim
      (OpenTuring.SetTheory.Rank.ordinal_subset_level σ i (σ.ordinal.toIsTransitive.transitive _ aσ _ hi)) psRank
    have wRank := RelativeHierarchy.pair_at_limit δ closed (OpenTuring.SetTheory.Rank.ordinal_subset_level δ y hy) uRank
    obtain ⟨w,hw,i',p',y',u',same,rfl,hy',hu',ext,yes⟩ := reflects _ zRank
      ⟨_,wRank,i,ps,y,u,rfl,rfl,hy,hu,superset,supports⟩
    obtain ⟨rfl,rfl⟩ := kpair_inj same
    obtain ⟨yr,ur⟩ := pair_components_in (OpenTuring.SetTheory.Rank.level_transitive σ) hw
    have hit := (levy_amalgamate reg nat dc (cumulativeLevel_mono (le_of_lt lt)) hp
      (small_coordinates σ zero hu' ur) ext).1
    refine ⟨_,hit,fun _ hz => mem_union_iff.mpr (.inl hz),.inl ⟨y',
      (OpenTuring.SetTheory.Rank.ordinal_mem_level_iff (δ.ordinal.of_mem hy').toOrdinal σ).mp yr,?_⟩⟩
    obtain ⟨v,hv,sub,edge⟩ := yes
    exact ⟨v,hv,fun z hz => mem_union_iff.mpr (.inr (sub z hz)),edge⟩
  · exact ⟨p,hp,subset_refl _,.inr fun u hu ext y hy yes => possible ⟨y,hy,u,hu,subset_trans psSub ext,yes⟩⟩

end OpenTuring.SetTheory.Forcing
