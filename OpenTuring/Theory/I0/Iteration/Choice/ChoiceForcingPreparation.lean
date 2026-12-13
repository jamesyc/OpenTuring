module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingDecisions
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingOrbitEnumeration
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingTheta

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono mem_cumulativeLevel)
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.OrdinalChoice OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The strengthened rank theory gives a proper I₀ witness and a collapse
length with dense simultaneous deciders for every name for a subset of
that witness's lower rank. The set to be enumerated may be chosen later. -/
theorem strong_rank_prepares_collapse (strong : V↓[ℒₛₑₜ] ⊧ strengthenedRank) :
    ∃ γ κ θ : Ordinal V, ∃ W X U g : V, Witness (γ : V) (κ : V) W X U g ∧
      OpenTuring.SetTheory.Rank.SuccClosed γ ∧ OpenTuring.SetTheory.Rank.SuccClosed θ ∧ (0 : V) ∈ (θ : V) ∧
      ∀ C r : V, let Q := historySpace (θ : V) C
        ∃ B ⊆ Q, (∀ p ∈ Q, ∃ q ∈ B, p ⊆ q) ∧
          ∀ q ∈ B, ∀ x ∈ W, Supports Q r x q ∨ ∀ t ∈ Q, q ⊆ t → ¬Supports Q r x t := by
  obtain ⟨height,raw,choice,atHeight,bad⟩ := models_strengthened.mp strong
  obtain ⟨γ,closed,infinite,⟨code,coded,moved⟩,least⟩ := RankStatement.embedding_at_least_limit (rank_of_strengthened strong)
  have le : γ ≤ height := le_of_not_gt fun h => by
    obtain ⟨x,hx,no⟩ := bad
    exact no (least height h raw atHeight x hx)
  have dc := choice.mono le
  letI : IsOrdinal (γ : V) := γ.ordinal
  have pointed := dc.pointed infinite
  let W := cumulativeLevel (γ : V)
  let X := cumulativeLevel (γ.succ : V)
  letI := class_zf X
  have naturals : (ω : V) ⊆ W := subset_trans infinite (OpenTuring.SetTheory.Rank.ordinal_subset_level γ)
  have widen : W ⊆ X := cumulativeLevel_mono (le_of_lt γ.lt_succ)
  obtain ⟨κ,below,changes,before⟩ := rank_graph_has_critical γ closed coded moved
  obtain ⟨s,sIn,orbit,supremum,w,agrees⟩ := minimal_rank_iteration γ κ closed coded moved least below changes before pointed
  have stages := enumerate_along_critical_orbit γ κ closed below (X := X) rfl coded before orbit w.classMap_elementary agrees (dc.mono (le_of_lt below))
  let stage (n : V) := cumulativeLevel (znth s n)
  have defStage : ℒₛₑₜ-function₁[V] stage := by
    have level := OpenTuring.SetTheory.Rank.cumulativeLevel_defined (V := V)
    unfold stage
    definability
  have seq : Seq s := ⟨IsFunction.of_mem orbit.indexed,ω,domain_eq_of_mem_function orbit.indexed,inferInstance⟩
  have len := seq.lh_eq_of (domain_eq_of_mem_function orbit.indexed)
  have ord (n : V) (hn : n ∈ (ω : V)) : znth s n ∈ (γ : V) :=
    (mem_of_mem_functions orbit.indexed (seq.znth (len.symm ▸ hn))).2
  have covers (x : V) (hx : x ∈ W) : ∃ n ∈ (ω : V), x ∈ stage n := by
    obtain ⟨b,hb,small⟩ := (mem_cumulativeLevel γ).mp hx
    obtain ⟨k,hk,bk⟩ := mem_sUnion_iff.mp (supremum.symm ▸ hb)
    obtain ⟨n,hit⟩ := mem_range_iff.mp hk
    have hn := (mem_of_mem_functions orbit.indexed hit).1
    let δ := (γ.ordinal.of_mem (ord n hn)).toOrdinal
    have enters : b ∈ znth s n := (seq.znth_eq_of_mem hit).symm ▸ bk
    exact ⟨n,hn,(mem_cumulativeLevel δ).mpr ⟨b,enters,small⟩⟩
  have enumerates (n : V) (hn : n ∈ (ω : V)) : ∃ α : Ordinal V, α ≤ γ ∧ ∃ f ∈ stage n ^ (α : V), range f = stage n := by
    by_cases pop : IsNonempty (stage n)
    · let δ := (γ.ordinal.of_mem (ord _ (ω_succ_closed hn))).toOrdinal
      have before' := orbit.increasing n hn
      obtain ⟨a,ha,f,fn,onto⟩ := stages _ (ω_succ_closed hn) _ (OpenTuring.SetTheory.Rank.level_in_level δ before') pop
      exact ⟨(δ.ordinal.of_mem ha).toOrdinal,le_of_lt (γ.ordinal.toIsTransitive.transitive _ (ord _ (ω_succ_closed hn)) _ ha),f,fn,onto⟩
    · have empty : stage n = ∅ := Classical.byContradiction fun h => pop (ne_empty_iff_isNonempty.mp h)
      exact ⟨⊥,bot_le,∅,by simp [empty],by simp [empty]⟩
  obtain ⟨θ,theta,_⟩ := carrierTheta_exists_unique X
  let limit := theta.1.toOrdinal
  obtain ⟨q,qf,qo⟩ := (rank_carrier_presentation γ closed naturals (X := X) rfl).square
  have graph := (class_function_iff q (basePoint X) (basePoint X ×ˢ basePoint X)).mp qf
  rw [class_product_val] at graph
  have onto : range q.val = X ×ˢ X := (class_range_val q).symm.trans ((congrArg Subtype.val qo).trans (class_product_val _ _))
  have small : (ω : V) ⊆ X := subset_trans naturals widen
  have origin := small (0 : V) zero_mem_ω
  have other := small (1 : V) (ofNat_mem_ω 1)
  have ne : (1 : V) ≠ 0 := Ne.symm SetTheory.zero_ne_one
  obtain ⟨nonzero,succ⟩ := carrierTheta_succClosed theta origin other ne graph onto
  have bound := theta_bounds_lengths theta origin other ne graph onto γ (subset_trans (OpenTuring.SetTheory.Rank.ordinal_subset_level γ) widen) dc
  letI : IsOrdinal θ := theta.1
  have positive : (0 : V) ∈ θ := IsOrdinal.empty_mem_iff_nonempty.mpr (ne_empty_iff_isNonempty.mp nonzero)
  exact ⟨γ,κ,limit,W,X,_,_,w,closed,succ,positive,fun C r =>
    countable_union_decisions (θ := limit) (C := C) infinite bound dc stage defStage covers enumerates r⟩

end OpenTuring.Theory.I0.Iteration
