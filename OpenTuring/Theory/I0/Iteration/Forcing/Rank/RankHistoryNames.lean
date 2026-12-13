module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankChecks

@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono mem_cumulativeLevel)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private noncomputable def up (α : Ordinal V) := α.succ.succ.succ

private theorem up_above (α : Ordinal V) : α ≤ up α :=
  le_trans α.lt_succ.le (le_trans α.succ.lt_succ.le α.succ.succ.lt_succ.le)

private theorem up_below {α θ : Ordinal V} (cl : OpenTuring.SetTheory.Rank.SuccClosed θ) (h : α < θ) : up α < θ :=
  cl _ (cl _ (cl α h))

theorem product_in_limit {A B : V} (θ : Ordinal V) (cl : OpenTuring.SetTheory.Rank.SuccClosed θ)
    (ha : A ∈ cumulativeLevel θ.val) (hb : B ∈ cumulativeLevel θ.val) : A ×ˢ B ∈ cumulativeLevel θ.val := by
  obtain ⟨a,aa,subA⟩ := (mem_cumulativeLevel θ).mp ha
  obtain ⟨b,bb,subB⟩ := (mem_cumulativeLevel θ).mp hb
  let α := (θ.ordinal.of_mem aa).toOrdinal
  let β := (θ.ordinal.of_mem bb).toOrdinal
  let δ := max α β
  have bound : δ < θ := max_lt_iff.mpr ⟨aa,bb⟩
  apply (mem_cumulativeLevel θ).mpr
  refine ⟨δ.succ.succ.val,cl _ (cl δ bound),fun x hx => ?_⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_prod_iff.mp hx
  exact ordered_pair_rank δ (cumulativeLevel_mono (le_max_left α β) _ (subA u hu))
    (cumulativeLevel_mono (le_max_right α β) _ (subB v hv))

private theorem name_pair_bound (α : Ordinal V) {Q a b : V} (smallQ : Q ⊆ cumulativeLevel α.val)
    (ha : a ∈ cumulativeLevel α.val) (hb : b ∈ cumulativeLevel α.val) :
    unorderedName Q a b ∈ cumulativeLevel (up α).val := by
  rw [show (up α).val = α.succ.succ.succ.val from rfl,OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
  intro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_prod_iff.mp hz
  apply ordered_pair_rank α _ (smallQ _ hv)
  rcases mem_insert.mp hu with rfl | last
  · exact ha
  · exact (mem_singleton_iff.mp last).symm ▸ hb

private theorem name_kpair_bound (α : Ordinal V) {Q a b : V} (smallQ : Q ⊆ cumulativeLevel α.val)
    (ha : a ∈ cumulativeLevel α.val) (hb : b ∈ cumulativeLevel α.val) :
    orderedName Q a b ∈ cumulativeLevel (up (up α)).val :=
  name_pair_bound (up α) (subset_trans smallQ (cumulativeLevel_mono (up_above α)))
    (name_pair_bound α smallQ ha ha) (name_pair_bound α smallQ ha hb)

noncomputable def historyEdge (Q one s i : V) : V := orderedName Q (checkName one i) (value s i)

theorem historyEdge_definable (Q one s : V) : ℒₛₑₜ-function₁[V] (historyEdge Q one s) := by
  have := checkName_definable (V := V) one
  unfold historyEdge orderedName unorderedName
  definability

/-- A name for a graph whose indices are checked and whose entries
are the evaluations of the names supplied by a ground history. -/
noncomputable def historyName (Q one s : V) : V :=
  (repl (historyEdge Q one s) (historyEdge_definable Q one s) (domain s)) ×ˢ Q

theorem historyName_rank {Q s B i : V} (θ γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed θ)
    (small : γ < θ) (indices : i ⊆ γ.val) (qIn : Q ∈ cumulativeLevel θ.val) (bIn : B ∈ cumulativeLevel θ.val)
    (fn : s ∈ B ^ i) : historyName Q ∅ s ∈ cumulativeLevel θ.val := by
  obtain ⟨a,ha,qSub⟩ := (mem_cumulativeLevel θ).mp qIn
  obtain ⟨b,hb,bSub⟩ := (mem_cumulativeLevel θ).mp bIn
  obtain ⟨c,hc,checks⟩ := check_rank_bound γ θ closed small
  let α := (θ.ordinal.of_mem ha).toOrdinal
  let β := (θ.ordinal.of_mem hb).toOrdinal
  let δ := max (max α β) c
  have bound : δ < θ := max_lt_iff.mpr ⟨max_lt_iff.mpr ⟨ha,hb⟩,hc⟩
  have qs : Q ⊆ cumulativeLevel δ.val := subset_trans qSub
    (cumulativeLevel_mono ((le_max_left α β).trans (le_max_left _ c)))
  have bs : B ⊆ cumulativeLevel δ.val := subset_trans bSub
    (cumulativeLevel_mono ((le_max_right α β).trans (le_max_left _ c)))
  let δ' := up (up δ)
  have enough := up_below closed (up_below closed (up_below closed bound))
  apply cumulativeLevel_mono (le_of_lt enough)
  rw [show (up (up (up δ))).val = δ'.succ.succ.succ.val from rfl,OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
  intro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_prod_iff.mp hz
  obtain ⟨t,ht,rfl⟩ := (repl_spec (historyEdge_definable Q ∅ s)).mp hu
  have ti := domain_eq_of_mem_function fn ▸ ht
  have check : checkName ∅ t ∈ cumulativeLevel δ.val := cumulativeLevel_mono (le_max_right _ c) _
    (checks t (OpenTuring.SetTheory.Rank.ordinal_subset_level γ _ (indices t ti)))
  have valB := (mem_of_mem_functions fn (function_value_entry fn ti)).2
  exact ordered_pair_rank δ' (name_kpair_bound δ qs check (bs _ valB))
    (cumulativeLevel_mono ((up_above δ).trans (up_above (up δ))) _ (qs _ hv))

variable {Q order one : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)
variable (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)

theorem historyName_value (s : V) (z : GenericExtension trans G refl) :
    letI := generic_extension_zf trans G refl topIn top
    let N := genericNameModel trans G refl
    z ∈ N.val (historyName Q one s) ↔ ∃ i ∈ domain s, z = (⟨check trans G refl one i,N.val (value s i)⟩ₖ : GenericExtension trans G refl) := by
  let := generic_extension_zf trans G refl topIn top
  let N := genericNameModel trans G refl
  change z ∈ N.val (historyName Q one s) ↔ _
  rw [historyName,N.full_name]
  constructor
  · rintro ⟨n,hn,rfl⟩
    obtain ⟨i,hi,rfl⟩ := (repl_spec _).mp hn
    exact ⟨i,hi,N.val_ordered _ _⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨historyEdge Q one s i,(repl_spec _).mpr ⟨i,hi,rfl⟩,N.val_ordered _ _⟩

end OpenTuring.SetTheory.Forcing.RankForcing
