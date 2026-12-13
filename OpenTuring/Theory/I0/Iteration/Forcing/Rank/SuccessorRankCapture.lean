module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingOuterTailChoice
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.MasterCharts
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.PrefixFilterTable
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.TailRankAgreement

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (compose_onto)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open RankForcing OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {cuts widths ranks : V} {height : Ordinal V} (h : History cuts widths ranks height.val)
local notation "S" => posets h.graph
local notation "O" => orders h.graph
local notation "P[" i "]" => limitPoset S cuts i
local notation "R[" i "]" => limitOrder S O cuts i

/-- At rank β+1 the next prefix has already enumerated the names for
Vβ. Its closed tail preserves all subsets of that earlier rank. -/
theorem History.successor_rank_capture (nonzero : (∅ : V) ∉ cuts)
    (ord : ∀ i ∈ height.val, IsOrdinal (value widths i))
    (positive : ∀ i ∈ height.val, (∅ : V) ∈ value widths i)
    (natWidths : ∀ i ∈ height.val, (ω : V) ⊆ value widths i)
    (regular : ∀ i ∈ height.val, ForcesRegular (P[i]) (R[i]) (topThread i) (value widths i))
    (short : ∀ i ∈ height.val, ForcesShort (P[i]) (R[i]) (topThread i) (value widths i))
    (valid : ∀ i ∈ height.val, Inaccessible (value ranks i) ∧ value widths i ∈ value ranks i)
    (later : ∀ i ∈ height.val, ∀ t ∈ i, value ranks t ⊆ value widths i)
    (direct : ∀ c ∈ cuts, c ∈ height.val ∧ Inaccessible c ∧ ∀ t ∈ c, value ranks t ∈ c)
    (β : Ordinal V) (fits : β.succ < height) (noCut : β.succ.val ∉ cuts)
    (nextWidth : value widths β.succ.val = value ranks β.val)
    (inside : β.val ∈ value ranks β.val)
    (small : P[β.val] ∈ cumulativeLevel (value ranks β.val))
    (full : OrderLaws (P[height.val]) (R[height.val]) (topThread height.val))
    (G : GroundGeneric (P[height.val]) (Refines (R[height.val]))) (early : PrefixValues h full G β) :
    letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
    let checkFull := check full.2.1 G full.1 (topThread height.val)
    (∀ x ∈ cumulativeLevel (checkFull β.val), ∃ a ∈ rankNames (P[β.val]) β.val,
      x = nameValue early.filter (checkFull a)) →
      ∃ late : PrefixValues h full G β.succ,
        ∀ x ∈ cumulativeLevel (checkFull β.succ.val), ∃ a ∈ rankNames (P[β.succ.val]) β.succ.val,
          x = nameValue late.filter (checkFull a) := by
  letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
  let checkFull := check full.2.1 G full.1 (topThread height.val)
  change (∀ x ∈ cumulativeLevel (checkFull β.val), ∃ a ∈ rankNames (P[β.val]) β.val,
    x = nameValue early.filter (checkFull a)) → _
  intro source
  have earlyFits : β < height := β.lt_succ.trans fits
  let γ := (ord β.val earlyFits).toOrdinal
  have rankValid := valid β.val earlyFits
  let δ := rankValid.1.1.toOrdinal
  have low : γ.val ∈ value widths β.succ.val := (congrArg (fun x : V => γ.val ∈ x) nextWidth).mpr rankValid.2
  obtain ⟨base,H,projects,dc,Q,order,one,laws,K,e,edges,closed,checks,F,filter,values⟩ :=
    h.full_tail_for_short nonzero ord positive regular short valid later direct β.succ γ fits low full G
  let late : PrefixValues h full G β.succ := ⟨base,H,projects,F,filter⟩
  let A := rankNames (P[β.val]) β.val
  have reg := inaccessible_regular δ rankValid.1
  have oneIn : (1 : V) ∈ δ.val := rankValid.1.1.toIsTransitive.transitive _ rankValid.1.2.1 _ one_mem_ω
  have nameSmall : A ∈ cumulativeLevel δ.val :=
    rankNames_small δ (regular_length_succ_closed δ oneIn reg) reg small β inside
  letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
  let f := checkEmbedding base.2.1 H base.1 base.2.2.1 base.2.2.2
  let tβ := (f.map_ordinal β.val β.ordinal).toOrdinal
  let κ := (f.map_ordinal γ.val γ.ordinal).toOrdinal
  let X := cumulativeLevel tβ.val
  let p := late.embedding
  let N := genericNameModel base.2.1 H base.1
  letI := generic_extension_zf laws.2.1 K laws.1 laws.2.2.1 laws.2.2.2
  let tail := checkEmbedding laws.2.1 K laws.1 laws.2.2.1 laws.2.2.2
  have maps (x : GenericExtension base.2.1 H base.1) : e (tail.toEmbedding x) = p.toEmbedding x := by
    obtain ⟨u,rfl⟩ := N.onto x
    exact (values u).trans (late.eval_name u).symm
  have inFull (x : GenericExtension base.2.1 H base.1) (hx : x ∈ X) :
      p.toEmbedding x ∈ cumulativeLevel (checkFull β.val) := by
    have inImage := (RankForcing.map_level_subset p tβ) _ ((p.mem_iff _ _).mpr hx)
    change p.toEmbedding x ∈ cumulativeLevel (p.toEmbedding (f.toEmbedding β.val)) at inImage
    have label : p.toEmbedding (f.toEmbedding β.val) = checkFull β.val := late.checked_ground β.val
    rw [label] at inImage
    exact inImage
  have agreeSubsets : ∀ z ⊆ p.toEmbedding X, ∃ y, p.toEmbedding y = z := by
    by_cases empty : X = ∅
    · intro z sub
      have de : p.toEmbedding X = ∅ := (congrArg p.toEmbedding empty).trans p.map_empty
      have eq := subset_empty_iff_eq_empty.mp (de ▸ sub)
      exact ⟨∅,p.map_empty.trans eq.symm⟩
    obtain ⟨x,hx⟩ := (ne_empty_iff_isNonempty.mp empty).nonempty
    obtain ⟨y,hy,_⟩ := source _ (inFull x hx)
    have pop : IsNonempty A := ⟨y,hy⟩
    let initial : OrderLaws (P[β.val]) (R[β.val]) (topThread β.val) :=
      h.order_laws_below nonzero β earlyFits.le (fun k hk => positive k (earlyFits.le k hk))
    obtain ⟨c,cf,onto⟩ := h.ground_chart_after_collapse nonzero β β.succ γ δ le_rfl fits.le noCut
      (fun k hk => positive k (fits.le k hk)) rfl rfl (natWidths β.val earlyFits) nameSmall pop
      (fun J => (forcesRegular_iff initial γ.val).mp (regular β.val earlyFits) J) H
    obtain ⟨B,filterEq,ranks⟩ := early.expand_filter nonzero positive late (le_of_lt β.lt_succ) fits.le
    let eval (a : GenericExtension base.2.1 H base.1) := nameValue B a
    have defEval : ℒₛₑₜ-function₁[GenericExtension base.2.1 H base.1] eval :=
      DefinableFunction₂.comp (F := nameValue) (hF := nameValue_defines.to_definable)
        (DefinableFunction.const B) (DefinableFunction.projection 0)
    let u := functionGraphOver (f.toEmbedding A) eval defEval
    have uf : u ∈ X ^ f.toEmbedding A := functionGraphOver_function _ _ _ _ fun a ha => by
      obtain ⟨b,hb,rfl⟩ := (f.mem_image_iff a A).mp ha
      exact ranks β b hb
    have uOnto : range u = X := by
      apply mem_ext_iff.mpr
      refine fun z => ⟨range_subset_of_mem_function uf z,fun hz => ?_⟩
      obtain ⟨a,ha,eq⟩ := source _ (inFull z hz)
      have same : p.toEmbedding (eval (f.toEmbedding a)) = nameValue early.filter (checkFull a) := by
        change p.toEmbedding (nameValue B (f.toEmbedding a)) = _
        have label : p.toEmbedding (f.toEmbedding a) = checkFull a := late.checked_ground a
        rw [p.map_nameValue,filterEq,label]
      have v : eval (f.toEmbedding a) = z := p.toEmbedding.injective (same.trans eq.symm)
      exact mem_range_of_kpair_mem ((functionGraphOver_apply _ _ _ _ _).mpr ⟨(f.mem_iff _ _).mpr ha,v.symm⟩)
    have combined := compose_function cf uf
    have covers := compose_onto uf onto uOnto
    have stays := closed_tail_preserves_subsets laws K κ dc closed combined covers
    intro z sub
    have small : e.symm z ⊆ tail.toEmbedding X := by
      intro a ha
      apply (edges a (tail.toEmbedding X)).mpr
      rw [maps]
      exact sub _ (by simpa only [Equiv.apply_symm_apply] using (edges a (e.symm z)).mp ha)
    obtain ⟨a,eq⟩ := stays (e.symm z) small
    exact ⟨a,(maps a).symm.trans ((congrArg e eq).trans (e.apply_symm_apply z))⟩
  have ranks := p.rank_eq_of_subsets tβ agreeSubsets tβ.succ le_rfl
  have successor : f.toEmbedding β.succ.val = tβ.succ.val := f.map_succ β.val
  have label : p.toEmbedding (f.toEmbedding β.succ.val) = checkFull β.succ.val := late.checked_ground β.succ.val
  have raw : p.toEmbedding (cumulativeLevel (f.toEmbedding β.succ.val)) = cumulativeLevel (checkFull β.succ.val) := by
    rw [successor,ranks,← successor,label]
  refine ⟨late,fun x hx => ?_⟩
  obtain ⟨y,hy,eq⟩ := (p.mem_image_iff x (cumulativeLevel (f.toEmbedding β.succ.val))).mp (raw.symm ▸ hx)
  have pool := rankNames_value base.2.1 H base.1 base.2.2.1 base.2.2.2 β.succ
  obtain ⟨a,ha,read⟩ := (N.full_name (rankNames (P[β.succ.val]) β.succ.val) y).mp (pool.symm ▸ hy)
  exact ⟨a,ha,eq.trans ((congrArg p.toEmbedding read).symm.trans (late.eval_name a))⟩

end OpenTuring.SetTheory.Forcing.Iteration
