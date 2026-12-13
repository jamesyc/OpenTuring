module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.FullRankCoverage
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.PowerPresentation

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.OrdinalChoice RankForcing
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {cuts widths ranks : V} {height : Ordinal V} (h : History cuts widths ranks height.val)
variable (full : OrderLaws (limitPoset (posets h.graph) cuts height.val)
  (limitOrder (posets h.graph) (orders h.graph) cuts height.val) (topThread height.val))
variable (G : GroundGeneric (limitPoset (posets h.graph) cuts height.val)
  (Refines (limitOrder (posets h.graph) (orders h.graph) cuts height.val)))

omit [Countable V] in
/-- Interpret bounded-prefix names in a common full generic, then take
unions along a ground countable clock. The resulting chart presents
every element of the new successor rank using checked old carrier codes. -/
theorem History.successor_rank_chart (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    (nat : Ordinal.ω (V := V) < height) {s : V} (sf : s ∈ height.val ^ (ω : V))
    (cofinal : ∀ b ∈ height.val, ∃ n ∈ (ω : V), b ∈ value s n)
    (groundDC : HistoryChoice (ω : V)) (ωClosed : ClosedChoice.ClosedThrough
      (limitPoset (posets h.graph) cuts height.val) (limitOrder (posets h.graph) (orders h.graph) cuts height.val) (Ordinal.ω (V := V)))
    (long : letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
      HistoryChoice (check full.2.1 G full.1 (topThread height.val) height.val))
    (coverage : letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
      let f := check full.2.1 G full.1 (topThread height.val)
      ∀ x ∈ cumulativeLevel (f height.val), ∃ i : Ordinal V, i < height ∧
        ∃ p : PrefixValues h full G i, ∃ a ∈ cumulativeLevel height.val, x = nameValue p.filter (f a)) :
    letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
    let j := checkEmbedding full.2.1 G full.1 full.2.2.1 full.2.2.2
    let K := (j.map_ordinal height.val height.ordinal).toOrdinal
    ∃ T ⊆ cumulativeLevel height.succ.val, ∃ E ∈ cumulativeLevel K.succ.val ^ j.toEmbedding T,
      range E = cumulativeLevel K.succ.val := by
  letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
  let M := GenericExtension full.2.1 G full.1
  let j := checkEmbedding full.2.1 G full.1 full.2.2.1 full.2.2.2
  let f := j.toEmbedding
  let K := (j.map_ordinal height.val height.ordinal).toOrdinal
  let W := cumulativeLevel height.val
  let C := height.val ×ˢ W
  obtain ⟨filters,_,atFilter⟩ := h.prefix_filter_table full G
  let get (z : M) := nameValue (value filters (kpair.π₁ z)) (kpair.π₂ z)
  have dg : ℒₛₑₜ-function₁[M] get :=
    DefinableFunction₂.comp (F := nameValue) (hF := nameValue_defines.to_definable)
      (DefinableFunction₂.comp (F := value) (DefinableFunction.const filters)
        (DefinableFunction₁.comp (F := kpair.π₁) (DefinableFunction.projection 0)))
      (DefinableFunction₁.comp (F := kpair.π₂) (DefinableFunction.projection 0))
  let E := functionGraphOver (f C) get dg
  have typed : E ∈ cumulativeLevel K.val ^ (f C) := by
    apply functionGraphOver_function (f C) (cumulativeLevel K.val) get dg
    intro z hz
    obtain ⟨t,ht,rfl⟩ := (j.mem_image_iff z C).mp hz
    obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod_iff.mp ht
    change nameValue _ _ ∈ cumulativeLevel K.val
    rw [j.map_kpair,kpair.π₂_kpair]
    exact value_rank _ K _ (map_level_subset j height _ ((j.mem_iff a W).mpr ha))
  have onto : range E = cumulativeLevel K.val := by
    apply SetTheory.subset_antisymm (range_subset_of_mem_function typed)
    intro z hz
    obtain ⟨i,ih,p,a,ha,eq⟩ := coverage z hz
    let t := (⟨i.val,a⟩ₖ : V)
    have tc : t ∈ C := mem_prod_iff.mpr ⟨i.val,ih,a,ha,rfl⟩
    apply mem_range_of_kpair_mem (x := f t)
    apply (functionGraphOver_apply _ _ _ _ _).mpr
    refine ⟨(j.mem_iff _ _).mpr tc,?_⟩
    have pair : f t = (⟨f i.val,f a⟩ₖ : M) := j.map_kpair i.val a
    have read : value filters (f i.val) = p.filter := atFilter i ih p
    change z = nameValue (value filters (kpair.π₁ (f t))) (kpair.π₂ (f t))
    rw [pair,kpair.π₁_kpair,kpair.π₂_kpair,read]
    exact eq
  have atω : (ω : M) ∈ K.val := j.map_omega ▸ (j.mem_iff _ _).mpr nat
  have clock : f s ∈ K.val ^ (ω : M) := j.map_omega ▸ j.map_function sf
  have past (b : M) (bh : b ∈ K.val) : ∃ n ∈ (ω : M), b ∈ value (f s) n := by
    obtain ⟨x,hx,rfl⟩ := (j.mem_image_iff b height.val).mp bh
    obtain ⟨n,hn,hit⟩ := cofinal x hx
    exact ⟨f n,j.map_omega ▸ (j.mem_iff _ _).mpr hn,(j.map_function_value sf hn) ▸ (j.mem_iff _ _).mpr hit⟩
  letI : IsOrdinal K.val := K.ordinal
  have dc := HistoryChoice.pointed (height := K.val) long (K.ordinal.toIsTransitive.transitive _ atω)
  obtain ⟨F,ff,fills,_⟩ := j.power_presentation C K (f s) E clock past typed onto dc
    (fun g gf => closed_sequence_is_ground full.2.1 G full.1 full.2.2.1 full.2.2.2 (Ordinal.ω (V := V)) groundDC ωClosed C g gf)
  have cs : C ⊆ W := by
    intro z hz
    obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod_iff.mp hz
    exact pair_at_limit height closed (OpenTuring.SetTheory.Rank.ordinal_subset_level height _ hi) ha
  have omegaSmall := subset_trans (height.ordinal.toIsTransitive.transitive _ nat) (OpenTuring.SetTheory.Rank.ordinal_subset_level height)
  refine ⟨C ^ (ω : V),?_,F,(OpenTuring.SetTheory.Rank.level_succ K).symm ▸ ff,(OpenTuring.SetTheory.Rank.level_succ K).symm ▸ fills⟩
  intro g hg
  rw [OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
  intro z hz
  obtain ⟨n,hn,t,ht,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hg z hz)
  exact pair_at_limit height closed (omegaSmall _ hn) (cs _ ht)

end OpenTuring.SetTheory.Forcing.Iteration
