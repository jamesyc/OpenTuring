module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.SuccessorRankCapture

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defined cumulativeLevel_mono mem_cumulativeLevel)
open RankForcing OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]

omit [Countable V] in
private theorem known_defined (h filters names : V) :
    ℒₛₑₜ-predicate[V] (fun a => a ∈ h → ∀ x ∈ cumulativeLevel a, ∃ n ∈ value names a,
      x = nameValue (value filters a) n) := by
  letI := (nameValue_defines (V := V)).to_definable
  letI := cumulativeLevel_defined (V := V)
  definability

variable {cuts widths ranks : V} {height : Ordinal V}
variable (h : History cuts widths ranks height.val)
local notation "S" => posets h.graph
local notation "O" => orders h.graph
local notation "P[" i "]" => limitPoset S cuts i
local notation "R[" i "]" => limitOrder S O cuts i

set_option maxHeartbeats 650000 in
/-- Rank β is available at prefix β. This induction uses checked tables
of name pools and projected filters in the full generic model. -/
theorem History.full_rank_has_bounded_names (nonzero : (∅ : V) ∉ cuts)
    (heightClosed : OpenTuring.SetTheory.Rank.SuccClosed height)
    (ord : ∀ i ∈ height.val, IsOrdinal (value widths i))
    (positive : ∀ i ∈ height.val, (∅ : V) ∈ value widths i)
    (natWidths : ∀ i ∈ height.val, (ω : V) ⊆ value widths i)
    (regular : ∀ i ∈ height.val, ForcesRegular (P[i]) (R[i]) (topThread i) (value widths i))
    (short : ∀ i ∈ height.val, ForcesShort (P[i]) (R[i]) (topThread i) (value widths i))
    (valid : ∀ i ∈ height.val, Inaccessible (value ranks i) ∧ value widths i ∈ value ranks i ∧
      i ∈ value ranks i ∧ value ranks i ∈ height.val ∧ ∀ t ∈ i, value ranks t ∈ value ranks i)
    (later : ∀ i ∈ height.val, ∀ t ∈ i, value ranks t ⊆ value widths i)
    (direct : ∀ c ∈ cuts, c ∈ height.val ∧ Inaccessible c ∧ ∀ t ∈ c, value ranks t ∈ c)
    (succRow : ∀ i : Ordinal V, i.succ < height → i.succ.val ∉ cuts ∧ value widths i.succ.val = value ranks i.val)
    (full : OrderLaws (P[height.val]) (R[height.val]) (topThread height.val))
    (G : GroundGeneric (P[height.val]) (Refines (R[height.val]))) :
    letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
    let f := check full.2.1 G full.1 (topThread height.val)
    ∀ x ∈ cumulativeLevel (f height.val), ∃ (i : Ordinal V), i < height ∧
      ∃ p : PrefixValues h full G i, ∃ a ∈ cumulativeLevel height.val, x = nameValue p.filter (f a) := by
  letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
  let M := GenericExtension full.2.1 G full.1
  let e := checkEmbedding full.2.1 G full.1 full.2.2.1 full.2.2.2
  let f := e.toEmbedding
  change ∀ x ∈ cumulativeLevel (f height.val), ∃ (i : Ordinal V), i < height ∧
    ∃ p : PrefixValues h full G i, ∃ a ∈ cumulativeLevel height.val, x = nameValue p.filter (f a)
  have ok (i : V) (hi : i ∈ height.val) : Inaccessible (value ranks i) ∧ value widths i ∈ value ranks i :=
    ⟨(valid i hi).1,(valid i hi).2.1⟩
  have small (i : Ordinal V) (hi : i < height) : P[i.val] ∈ cumulativeLevel (value ranks i.val) := by
    let δ := (valid i.val hi).1.1.toOrdinal
    exact h.initial_poset_small nonzero i δ hi.le (valid i.val hi).2.2.1 (valid i.val hi).1
      (fun k hk =>
        let early := height.ordinal.toIsTransitive.transitive _ hi _ hk
        ⟨(valid k early).1.1,(valid i.val hi).2.2.2.2 k hk,(valid k early).2.1,positive k early⟩)
  obtain ⟨names,fn,nameRead⟩ := bounded_name_table height heightClosed S cuts fun i hi =>
    ⟨(valid i.val hi).1.1.toOrdinal,(valid i.val hi).2.2.1,(valid i.val hi).2.2.2.1,
      (valid i.val hi).1,small i hi⟩
  obtain ⟨filters,ff,filterRead⟩ := h.prefix_filter_table full G
  letI : IsFunction (f names) := IsFunction.of_mem (e.map_function fn)
  have checkedNames (i : V) (hi : i ∈ height.val) :
      value (f names) (f i) = f (rankNames P[i] i) := by
    have edge := function_value_entry fn hi
    exact (value_of_entry ((e.edge_iff names i _).mpr edge)).trans (congrArg f (nameRead i hi))
  let Covered (i : Ordinal V) (p : PrefixValues h full G i) : Prop :=
    ∀ x ∈ cumulativeLevel (f i.val), ∃ a ∈ rankNames P[i.val] i.val, x = nameValue p.filter (f a)
  let Known (a : M) := a ∈ f height.val → ∀ x ∈ cumulativeLevel a, ∃ n ∈ value (f names) a,
    x = nameValue (value filters a) n
  have defKnown : ℒₛₑₜ-predicate[M] Known := known_defined (f height.val) filters (f names)
  have coverage (i : Ordinal V) (hi : i < height) (p : PrefixValues h full G i) :
      Known (f i.val) ↔ Covered i p := by
    change (f i.val ∈ f height.val → ∀ x ∈ cumulativeLevel (f i.val), ∃ n ∈ value (f names) (f i.val),
      x = nameValue (value filters (f i.val)) n) ↔ _
    have filterEq : value filters (f i.val) = p.filter := filterRead i hi p
    rw [checkedNames i.val hi,filterEq]
    constructor
    · intro step x hx
      obtain ⟨a,ha,eq⟩ := step ((e.mem_iff _ _).mpr hi) x hx
      obtain ⟨u,hu,rfl⟩ := (e.mem_image_iff a _).mp ha
      exact ⟨u,hu,eq⟩
    · intro step _ x hx
      obtain ⟨a,ha,eq⟩ := step x hx
      exact ⟨f a,(e.mem_iff _ _).mpr ha,eq⟩
  have all : ∀ a : Ordinal M, Known a.val := by
    apply transfinite_induction Known defKnown
    intro a ih ha
    obtain ⟨raw,rawIn,aEq⟩ := (e.mem_image_iff a.val height.val).mp ha
    let i := (height.ordinal.of_mem rawIn).toOrdinal
    have stage (k : Ordinal V) (ki : k < i) : Known (f k.val) := by
      let r := (e.map_ordinal k.val k.ordinal).toOrdinal
      have small : r < a := Ordinal.lt_def.mpr (aEq.symm ▸ (e.mem_iff _ _).mpr ki)
      exact ih r small
    have steady : Known (f i.val) := by
      classical
      by_cases zero : i = ⊥
      · obtain ⟨p⟩ := h.prefix_values nonzero positive (full := full) (G := G) i (le_of_lt rawIn)
        apply (coverage i rawIn p).mpr
        intro x hx
        have checkZero : f i.val = ∅ := (congrArg (fun b : Ordinal V => f b.val) zero).trans e.map_empty
        rw [checkZero] at hx
        change x ∈ cumulativeLevel (0 : M) at hx
        rw [OpenTuring.SetTheory.Rank.level_zero] at hx
        exact (not_mem_empty hx).elim
      by_cases successor : ∃ k : Ordinal V, i = k.succ
      · obtain ⟨k,eq⟩ := successor
        have fits : k.succ < height := eq ▸ (show i < height from rawIn)
        have old : k < i := eq.symm ▸ k.lt_succ
        obtain ⟨early⟩ := h.prefix_values nonzero positive (full := full) (G := G) k (le_of_lt (k.lt_succ.trans fits))
        have earlier := (coverage k (k.lt_succ.trans fits) early).mp (stage k old)
        obtain ⟨late,covered⟩ := h.successor_rank_capture nonzero ord positive natWidths regular short ok later direct
          k fits (succRow k fits).1 (succRow k fits).2 (valid k.val (k.lt_succ.trans fits)).2.2.1
          (small k (k.lt_succ.trans fits)) full G early earlier
        exact eq.symm ▸ (coverage k.succ fits late).mpr covered
      obtain ⟨late⟩ := h.prefix_values nonzero positive (full := full) (G := G) i (le_of_lt rawIn)
      apply (coverage i rawIn late).mpr
      intro x hx
      let t := (e.map_ordinal i.val i.ordinal).toOrdinal
      obtain ⟨b,bt,sub⟩ := (mem_cumulativeLevel t).mp hx
      obtain ⟨old,oldIn,eq⟩ := (e.mem_image_iff b i.val).mp bt
      let k := (i.ordinal.of_mem oldIn).toOrdinal
      have next : k.succ < i := by
        have le : k.succ ≤ i := fun z hz => by
          rcases mem_succ_iff.mp hz with rfl | inside
          · exact oldIn
          · exact i.ordinal.toIsTransitive.transitive _ oldIn _ inside
        exact lt_of_le_of_ne le (fun eq => successor ⟨k,eq.symm⟩)
      have earlyFits : k.succ < height := next.trans rawIn
      obtain ⟨early⟩ := h.prefix_values nonzero positive (full := full) (G := G) k.succ earlyFits.le
      have before : x ∈ cumulativeLevel (f k.succ.val) := by
        have fs : f k.succ.val = (e.map_ordinal k.val k.ordinal).toOrdinal.succ.val := e.map_succ k.val
        rw [fs,OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
        exact eq ▸ sub
      obtain ⟨name,hn,read⟩ := (coverage k.succ earlyFits early).mp (stage k.succ next) x before
      obtain ⟨y,hy,seen⟩ := early.expand_name nonzero positive late next.le (le_of_lt rawIn) k.succ hn
      letI := generic_extension_zf late.law.2.1 late.generic late.law.1 late.law.2.2.1 late.law.2.2.2
      let c := checkEmbedding late.law.2.1 late.generic late.law.1 late.law.2.2.1 late.law.2.2.2
      let N := genericNameModel late.law.2.1 late.generic late.law.1
      have level : (c.map_ordinal k.succ.val k.succ.ordinal).toOrdinal ≤ (c.map_ordinal i.val i.ordinal).toOrdinal :=
        Ordinal.le_def.mpr (c.map_subset next.le)
      have yi := cumulativeLevel_mono level _ hy
      have pool := rankNames_value late.law.2.1 late.generic late.law.1 late.law.2.2.1 late.law.2.2.2 i
      obtain ⟨u,hu,eqU⟩ := (N.full_name (rankNames P[i.val] i.val) y).mp (pool.symm ▸ yi)
      exact ⟨u,hu,read.trans (seen.symm.trans ((congrArg late.embedding.toEmbedding eqU).symm.trans (late.eval_name u)))⟩
    exact (aEq.symm ▸ steady) ha
  intro x hx
  let heightInExtension := (e.map_ordinal height.val height.ordinal).toOrdinal
  obtain ⟨b,bHeight,sub⟩ := (mem_cumulativeLevel heightInExtension).mp hx
  obtain ⟨raw,rawIn,eq⟩ := (e.mem_image_iff b height.val).mp bHeight
  let k := (height.ordinal.of_mem rawIn).toOrdinal
  let i := k.succ
  have hi : i < height := heightClosed k rawIn
  have localRank : x ∈ cumulativeLevel (f i.val) := by
    have si : f i.val = (e.map_ordinal k.val k.ordinal).toOrdinal.succ.val := e.map_succ k.val
    rw [si,OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
    exact eq ▸ sub
  obtain ⟨p⟩ := h.prefix_values nonzero positive (full := full) (G := G) i hi.le
  obtain ⟨z,hz,existsName⟩ := (coverage i hi p).mp (all (e.map_ordinal i.val i.ordinal).toOrdinal) x localRank
  have nameInRank : rankNames P[i.val] i.val ∈ cumulativeLevel height.val :=
    (congrArg (fun A : V => A ∈ cumulativeLevel height.val) (nameRead i.val hi)).mp
      (mem_of_mem_functions fn (function_value_entry fn hi)).2
  exact ⟨i,hi,p,z,(OpenTuring.SetTheory.Rank.level_transitive height).transitive _ nameInRank _ hz,existsName⟩

end OpenTuring.SetTheory.Forcing.Iteration
