module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.MasterThread
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.ResidualRows

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {cuts widths ranks graph : V} {κ i b height : Ordinal V}
variable (h : History cuts widths ranks height.val)
local notation "S" => posets h.graph
local notation "O" => orders h.graph
local notation "P[" i "]" => limitPoset S cuts i
local notation "R[" i "]" => limitOrder S O cuts i
local notation "A[" i "]" => rankLevyName (P[i]) (R[i]) (topThread i) (value widths i) (value ranks i)

/-- A master row combines the images from one prefix filter. Directedness
and preservation of the order supply compatibility, while the bounded
image chart supplies a short index in the row model. -/
theorem History.master_row_union {j : V → V} (elem : Elementary (· ∈ ·) j) (ki : κ ≤ i) (ib : i < b)
    (bh : b ≤ height) (jκ : j κ.val = b.val)
    (code : ∀ x ∈ cumulativeLevel height.val, value graph x = j x)
    (direct : κ.val ∈ cuts) (small : ∀ a ∈ κ.val, value S a ∈ cumulativeLevel κ.val) (oneIn : (1 : V) ∈ κ.val)
    (base : OrderLaws (P[κ.val]) (R[κ.val]) (topThread κ.val))
    (row : OrderLaws (P[i.val]) (R[i.val]) (topThread i.val))
    (H : GroundGeneric (P[κ.val]) (Refines (R[κ.val]))) (K : GroundGeneric (P[i.val]) (Refines (R[i.val])))
    (projects : PrefixFilter κ.val K H)
    (moves : ∀ p ∈ P[κ.val], j p ∈ P[b.val])
    (orderImage : ∀ p ∈ P[κ.val], ∀ q ∈ P[κ.val], Refines (R[κ.val]) p q → Refines (R[b.val]) (j p) (j q))
    (active : ∀ p, H.holds p → K.holds ((j p) ↾ i.val))
    (widthOrdinal : IsOrdinal (value widths i.val))
    (charts : letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
      let f := check base.2.1 H base.1 (topThread κ.val)
      ∀ B ∈ cumulativeLevel κ.val, IsNonempty B → ∃ α ∈ κ.val, ∃ c ∈ f B ^ f α, range c = f B)
    (room : letI := generic_extension_zf row.2.1 K row.1 row.2.2.1 row.2.2.2
      let f := checkEmbedding row.2.1 K row.1 row.2.2.1 row.2.2.2
      ∀ a : Ordinal V, a < κ → AdmitsUnions (f.map_ordinal _ widthOrdinal).toOrdinal (f.map_ordinal _ a.ordinal).toOrdinal) :
    letI := generic_extension_zf row.2.1 K row.1 row.2.2.1 row.2.2.2
    let N := genericNameModel row.2.1 K row.1
    let v := N.val (masterName S O cuts widths ranks κ.val (j κ.val) graph i.val)
    v ∈ N.val (A[i.val]) ∧ ∀ p, H.holds p → N.val (value (j p) i.val) ⊆ v := by
  letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
  letI := generic_extension_zf row.2.1 K row.1 row.2.2.1 row.2.2.2
  let M := GenericExtension row.2.1 K row.1
  let B := genericNameModel base.2.1 H base.1
  let N := genericNameModel row.2.1 K row.1
  let k := checkEmbedding base.2.1 H base.1 base.2.2.1 base.2.2.2
  let f := checkEmbedding row.2.1 K row.1 row.2.2.1 row.2.2.2
  let γ := (f.map_ordinal _ widthOrdinal).toOrdinal
  let X := cumulativeLevel (f.toEmbedding (value ranks i.val))
  let F := masterFamily (P[κ.val]) (topThread κ.val) (j κ.val) graph i.val
  let pool := ℘ (nameEntries (P[i.val]) (A[i.val]))
  let π := restrictionGraph (P[i.val]) κ.val
  have pf : π ∈ P[κ.val] ^ P[i.val] := restrictionGraph_function ki
  have proj (q : V) : H.holds q ↔ q ∈ P[κ.val] ∧ ∃ p, K.holds p ∧ Refines (R[κ.val]) (value π p) q :=
    (projects q).trans (and_congr_right fun _ => exists_congr fun p =>
      and_congr_right fun hp => by rw [restrictionGraph_reads (K.condition _ hp)])
  obtain ⟨filter,filterRead⟩ := projected_filter_set row.2.1 K row.1 row.2.2.1 row.2.2.2 pf H proj
  let e := intermediateEmbedding base.2.1 H base.1 f filterRead
  have agrees (z : V) : e.toEmbedding (k.toEmbedding z) = f.toEmbedding z :=
    intermediateEmbedding_check base.2.1 H base.1 base.2.2.1 base.2.2.2 f filterRead z
  have low := ki.trans (ib.le.trans bh)
  have stepIn : i.val ∈ b.val := ib
  have within : i.val ∈ j κ.val := jκ.symm ▸ stepIn
  have family (z : GenericExtension base.2.1 H base.1) :
      z ∈ B.val F ↔ ∃ p, H.holds p ∧ z = k.toEmbedding (value (j p) i.val) :=
    masterFamily_reads (κ := κ) (height := height) (steps := S) (cuts := cuts)
      (order := R[κ.val]) (one := topThread κ.val) (g := graph)
      base.2.1 H base.1 elem low code direct small i.val z
  obtain ⟨a,ha,c,cf,onto⟩ := masterFamily_chart (κ := κ) (height := height) (steps := S) (cuts := cuts)
    (order := R[κ.val]) (one := topThread κ.val) (g := graph) (t := i.val)
    base.2.1 H base.1 base.2.2.1 base.2.2.2 elem low code direct small oneIn within charts
  let α := (κ.ordinal.of_mem ha).toOrdinal
  let β := (f.map_ordinal _ α.ordinal).toOrdinal
  have rowEq := h.levy_row (bh i.val ib)
  have named : N.val (A[i.val]) = levy γ.val X := rank_levy_name row.2.1 row.1 row.2.2.1 row.2.2.2 _ _ K
  have legal {p : V} (hp : H.holds p) : coordinate (j p) i.val ∈ successorPoset (P[i.val]) (R[i.val]) (A[i.val]) :=
    rowEq.1 ▸ (mem_limit.mp (moves p (H.condition _ hp))).legal i.val ib
  have pooled {p : V} (hp : H.holds p) : value (j p) i.val ∈ pool :=
    ((successorPoset_reads _ _ _ _ _).mp (legal hp)).2.1
  have valMem {p : V} (hp : H.holds p) : N.val (value (j p) i.val) ∈ levy γ.val X := by
    rw [← named]
    simpa only [coordinate,kpair.π₁_kpair,kpair.π₂_kpair] using
      successor_value_mem row.2.1 row.1 K (legal hp) (by simpa only [coordinate,kpair.π₁_kpair] using active p hp)
  have larger {p q : V} (hp : H.holds p) (hq : H.holds q) (pq : Refines (R[κ.val]) p q) :
      N.val (value (j q) i.val) ⊆ N.val (value (j p) i.val) := by
    have cmp := (limitOrder_reads (mem_limit.mp (moves p (H.condition _ hp)))
      (mem_limit.mp (moves q (H.condition _ hq)))).mp
      (orderImage p (H.condition _ hp) q (H.condition _ hq) pq) i.val ib
    have below := (successorOrder_reads row.2.1 row.1 row.2.2.1 row.2.2.2 (legal hp) (legal hq)).mp (rowEq.2 ▸ cmp)
    simpa only [coordinate,kpair.π₁_kpair,kpair.π₂_kpair] using below.2 K (by simpa only [coordinate,kpair.π₁_kpair] using active p hp)
  let C := e.toEmbedding (B.val F)
  have cover (z : M) : z ∈ C ↔ ∃ p, H.holds p ∧ z = f.toEmbedding (value (j p) i.val) := by
    constructor
    · intro hz
      obtain ⟨y,hy,rfl⟩ := (e.mem_image _ _).mp hz
      obtain ⟨p,hp,rfl⟩ := (family y).mp hy
      exact ⟨p,hp,agrees _⟩
    · rintro ⟨p,hp,rfl⟩
      exact (e.mem_image _ _).mpr ⟨_,(family _).mpr ⟨p,hp,rfl⟩,(agrees _).symm⟩
  have subset : C ⊆ f.toEmbedding pool := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := (cover z).mp hz
    exact (f.mem_iff _ _).mpr (pooled hp)
  obtain ⟨eval,ef,_,evalRead⟩ := evaluation_graph_values row.2.1 K row.1 row.2.2.1 row.2.2.2 pool
  have lift : e.toEmbedding c ∈ C ^ β.val := by
    have mapped : e.toEmbedding c ∈ C ^ e.toEmbedding (k.toEmbedding a) := e.map_function cf
    rw [agrees a] at mapped
    exact mapped
  have ontoC : range (e.toEmbedding c) = C := e.map_onto cf onto
  let s := compose (e.toEmbedding c) (eval ↾ C)
  have sf := compose_function lift (ClosedChoice.restriction_fn ef subset)
  have chart (z : M) : z ∈ range s ↔ ∃ p, H.holds p ∧ z = N.val (value (j p) i.val) := by
    constructor
    · intro hz
      obtain ⟨u,hit⟩ := mem_range_iff.mp hz
      obtain ⟨v,first,last⟩ := kpair_mem_compose_iff.mp hit
      obtain ⟨p,hp,rfl⟩ := (cover _).mp (mem_of_mem_functions lift first).2
      exact ⟨p,hp,IsFunction.unique (hf := IsFunction.of_mem ef)
        (kpair_mem_restrict_iff.mp last).1 (evalRead _ (pooled hp))⟩
    · rintro ⟨p,hp,rfl⟩
      have yes := (cover _).mpr ⟨p,hp,rfl⟩
      obtain ⟨u,hu⟩ := mem_range_iff.mp (ontoC.symm ▸ yes)
      exact mem_range_of_kpair_mem (kpair_mem_compose_iff.mpr
        ⟨_,hu,kpair_mem_restrict_iff.mpr ⟨evalRead _ (pooled hp),yes⟩⟩)
  have typed : s ∈ levy γ.val X ^ β.val :=
    mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function sf) fun z hz => by
      obtain ⟨p,hp,rfl⟩ := (chart z).mp hz
      exact valMem hp
  have indexed (z : M) : z ∈ range s ↔ ∃ n ∈ pool, k.toEmbedding n ∈ B.val F ∧ z = N.val n := by
    rw [chart]
    constructor
    · rintro ⟨p,hp,eq⟩
      exact ⟨_,pooled hp,(family _).mpr ⟨p,hp,rfl⟩,eq⟩
    · rintro ⟨n,_,hit,eq⟩
      obtain ⟨p,hp,same⟩ := (family _).mp hit
      exact ⟨p,hp,eq.trans (congrArg N.val (k.toEmbedding.injective same))⟩
  letI := IsFunction.of_mem typed
  have compatible (u : M) (hu : u ∈ β.val) (v : M) (hv : v ∈ β.val) (x y z : M)
      (first : (⟨x,y⟩ₖ : M) ∈ value s u) (last : (⟨x,z⟩ₖ : M) ∈ value s v) : y = z := by
    obtain ⟨p,hp,pv⟩ := (chart _).mp (mem_range_of_kpair_mem (function_value_entry typed hu))
    obtain ⟨q,hq,qv⟩ := (chart _).mp (mem_range_of_kpair_mem (function_value_entry typed hv))
    obtain ⟨r,hr,rp,rq⟩ := H.directed hp hq
    exact IsFunction.unique (hf := (mem_levy.mp (valMem hr)).2.1)
      (larger hr hp rp _ (pv ▸ first)) (larger hr hq rq _ (qv ▸ last))
  have result := conditionalUnion_levy (one := topThread κ.val) row.2.1 row.1 K base.2.1 base.1 H pf
    (fun _ hp _ hq pq => restrictionGraph_mono ki hp hq pq) proj row.2.2.1 row.2.2.2
    (A[i.val]) F γ β X s (room α ha) typed indexed compatible
  exact ⟨named.symm ▸ result.1,fun p hp => result.2 _ (pooled hp) ((family _).mpr ⟨p,hp,rfl⟩)⟩

end OpenTuring.SetTheory.Forcing.Iteration
