module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.BoundedNameTable
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.MasterLift
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.ResidualRows

public section

open OpenTuring.OmegaInterpretation
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open RankForcing OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {cuts widths ranks : V} {height : Ordinal V}
variable (h : History cuts widths ranks height.val)
local notation "S" => posets h.graph
local notation "O" => orders h.graph
local notation "P[" i "]" => limitPoset S cuts i
local notation "R[" i "]" => limitOrder S O cuts i
variable (full : OrderLaws (limitPoset (posets h.graph) cuts height.val)
  (limitOrder (posets h.graph) (orders h.graph) cuts height.val) (topThread height.val))
variable (G : GroundGeneric (limitPoset (posets h.graph) cuts height.val)
  (Refines (limitOrder (posets h.graph) (orders h.graph) cuts height.val)))

/-- The prefix quotient and its filter as seen by the full generic.
The same data reads arbitrary name values without any extra choice. -/
structure PrefixValues (i : Ordinal V) where
  law : OrderLaws (P[i.val]) (R[i.val]) (topThread i.val)
  generic : GroundGeneric (P[i.val]) (Refines (R[i.val]))
  projects : PrefixFilter i.val G generic
  filter : (GenericExtension full.2.1 G full.1)
  reads : ∀ z : (GenericExtension full.2.1 G full.1), z ∈ filter ↔ ∃ p, generic.holds p ∧ z = (check full.2.1 G full.1 (topThread height.val)) p

variable {h full G}

noncomputable def PrefixValues.embedding {i : Ordinal V} (p : PrefixValues h full G i) :
    MembershipEndEmbedding (GenericExtension p.law.2.1 p.generic p.law.1) (GenericExtension full.2.1 G full.1) := by
  letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
  exact intermediateEmbedding p.law.2.1 p.generic p.law.1
    (checkEmbedding full.2.1 G full.1 full.2.2.1 full.2.2.2) p.reads

theorem PrefixValues.checked_ground {i : Ordinal V} (p : PrefixValues h full G i) (x : V) :
    p.embedding.toEmbedding (check p.law.2.1 p.generic p.law.1 (topThread i.val) x) = (check full.2.1 G full.1 (topThread height.val)) x := by
  letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
  exact intermediateEmbedding_check p.law.2.1 p.generic p.law.1 p.law.2.2.1 p.law.2.2.2
    (checkEmbedding full.2.1 G full.1 full.2.2.1 full.2.2.2) p.reads x

theorem PrefixValues.eval_name {i : Ordinal V} (p : PrefixValues h full G i) (x : V) :
    letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
    p.embedding.toEmbedding ((genericNameModel p.law.2.1 p.generic p.law.1).val x) =
      nameValue p.filter ((check full.2.1 G full.1 (topThread height.val)) x) := by
  letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
  exact intermediateEmbedding_mk p.law.2.1 p.generic p.law.1
    (checkEmbedding full.2.1 G full.1 full.2.2.1 full.2.2.2) p.reads x

variable [Countable V] (nonzero : (∅ : V) ∉ cuts) (pos : ∀ k ∈ height.val, (∅ : V) ∈ value widths k)

include nonzero pos in
theorem History.prefix_values (h : History cuts widths ranks height.val)
    {full : OrderLaws (limitPoset (posets h.graph) cuts height.val)
      (limitOrder (posets h.graph) (orders h.graph) cuts height.val) (topThread height.val)}
    {G : GroundGeneric (limitPoset (posets h.graph) cuts height.val)
      (Refines (limitOrder (posets h.graph) (orders h.graph) cuts height.val))}
    (i : Ordinal V) (hi : i ≤ height) : Nonempty (PrefixValues h full G i) := by
  let law := h.order_laws_below nonzero i hi fun k hk => pos k (hi k hk)
  obtain ⟨H,proj⟩ := h.initial_generic_below nonzero i height hi le_rfl pos G
  let π := restrictionGraph (limitPoset (posets h.graph) cuts height.val) i.val
  have fn := restrictionGraph_function (steps := posets h.graph) (cuts := cuts) hi
  have actual (q : V) :
      H.holds q ↔ q ∈ limitPoset (posets h.graph) cuts i.val ∧
        ∃ p, G.holds p ∧ Refines (limitOrder (posets h.graph) (orders h.graph) cuts i.val) (value π p) q :=
    (proj q).trans (and_congr_right fun _ => exists_congr fun p => and_congr_right fun gp => by
      rw [restrictionGraph_reads (G.condition _ gp)])
  obtain ⟨F,reads⟩ := projected_filter_set full.2.1 G full.1 full.2.2.1 full.2.2.2 fn H actual
  exact ⟨⟨law,H,proj,F,reads⟩⟩

include nonzero pos in
/-- Re-evaluate a bounded name from an earlier prefix in any later
prefix. Both interpretations are the same in the full generic. -/
theorem PrefixValues.expand_filter {a b : Ordinal V} (early : PrefixValues h full G a)
    (late : PrefixValues h full G b) (ab : a ≤ b) (bh : b ≤ height) :
    letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
    letI := generic_extension_zf late.law.2.1 late.generic late.law.1 late.law.2.2.1 late.law.2.2.2
    let f := check late.law.2.1 late.generic late.law.1 (topThread b.val)
    ∃ B : GenericExtension late.law.2.1 late.generic late.law.1,
      late.embedding.toEmbedding B = early.filter ∧
      ∀ (α : Ordinal V) (x : V), x ∈ rankNames (P[a.val]) α.val →
        nameValue B (f x) ∈ cumulativeLevel (f α.val) := by
  letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
  letI := generic_extension_zf late.law.2.1 late.generic late.law.1 late.law.2.2.1 late.law.2.2.2
  let f := checkEmbedding late.law.2.1 late.generic late.law.1 late.law.2.2.1 late.law.2.2.2
  let e := late.embedding
  obtain ⟨H,projects⟩ := h.initial_generic_below nonzero a b ab bh (fun k hk => pos k (bh k hk)) late.generic
  let law := h.order_laws_below nonzero a (ab.trans bh) fun k hk => pos k ((ab.trans bh) k hk)
  letI := generic_extension_zf law.2.1 H law.1 law.2.2.1 law.2.2.2
  have aligned := h.prefix_filter_trans nonzero ab bh le_rfl pos late.projects projects
  let π := restrictionGraph (P[b.val]) a.val
  have fn := restrictionGraph_function (steps := S) (cuts := cuts) ab
  have actual (z : V) : H.holds z ↔ z ∈ P[a.val] ∧ ∃ p, late.generic.holds p ∧ Refines (R[a.val]) (value π p) z :=
    (projects z).trans (and_congr_right fun _ => exists_congr fun p => and_congr_right fun gp => by
      rw [restrictionGraph_reads (late.generic.condition _ gp)])
  obtain ⟨B,reads⟩ := projected_filter_set late.law.2.1 late.generic late.law.1 late.law.2.2.1 late.law.2.2.2 fn H actual
  let j := intermediateEmbedding law.2.1 H law.1 f reads
  let N := genericNameModel law.2.1 H law.1
  let c := checkEmbedding law.2.1 H law.1 law.2.2.1 law.2.2.2
  have filterEq : e.toEmbedding B = early.filter := by
    apply mem_ext_iff.mpr
    intro z
    rw [e.mem_image_iff,early.reads]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨p,hp,rfl⟩ := (reads _).mp hy
      exact ⟨p,(early.projects p).mpr ((aligned p).mp hp),late.checked_ground p⟩
    · rintro ⟨p,hp,rfl⟩
      have active := (aligned p).mpr ((early.projects p).mp hp)
      exact ⟨f.toEmbedding p,(reads _).mpr ⟨p,active,rfl⟩,(late.checked_ground p).symm⟩
  refine ⟨B,filterEq,fun α x hx => ?_⟩
  let α' := (c.map_ordinal α.val α.ordinal).toOrdinal
  have inRank : N.val x ∈ cumulativeLevel α'.val := by
    change N.val x ∈ cumulativeLevel (check law.2.1 H law.1 (topThread a.val) α.val)
    rw [← rankNames_value law.2.1 H law.1 law.2.2.1 law.2.2.2 α]
    exact (N.full_name _ _).mpr ⟨x,hx,rfl⟩
  have atOld := (RankForcing.map_level_subset j α') _ ((j.mem_iff _ _).mpr inRank)
  have old : j.toEmbedding (c.toEmbedding α.val) = f.toEmbedding α.val :=
    intermediateEmbedding_check law.2.1 H law.1 law.2.2.1 law.2.2.2 f reads α.val
  change j.toEmbedding (N.val x) ∈ cumulativeLevel (j.toEmbedding (c.toEmbedding α.val)) at atOld
  rw [old] at atOld
  have readName : j.toEmbedding (N.val x) = nameValue B (f.toEmbedding x) :=
    intermediateEmbedding_mk law.2.1 H law.1 f reads x
  exact readName ▸ atOld

include nonzero pos in
theorem PrefixValues.expand_name {a b : Ordinal V} (early : PrefixValues h full G a)
    (late : PrefixValues h full G b) (ab : a ≤ b) (bh : b ≤ height) (α : Ordinal V)
    {x : V} (hx : x ∈ rankNames (P[a.val]) α.val) :
    letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
    letI := generic_extension_zf late.law.2.1 late.generic late.law.1 late.law.2.2.1 late.law.2.2.2
    let f := check late.law.2.1 late.generic late.law.1 (topThread b.val)
    ∃ y ∈ cumulativeLevel (f α.val), late.embedding.toEmbedding y = nameValue early.filter ((check full.2.1 G full.1 (topThread height.val)) x) := by
  letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
  letI := generic_extension_zf late.law.2.1 late.generic late.law.1 late.law.2.2.1 late.law.2.2.2
  let e := late.embedding
  obtain ⟨B,filter,ranks⟩ := early.expand_filter nonzero pos late ab bh
  refine ⟨nameValue B (check late.law.2.1 late.generic late.law.1 (topThread b.val) x),ranks α x hx,?_⟩
  change e.toEmbedding (nameValue B (check late.law.2.1 late.generic late.law.1 (topThread b.val) x)) = _
  rw [e.map_nameValue,filter,late.checked_ground]

end OpenTuring.SetTheory.Forcing.Iteration
