module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.FusionRow

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {cuts widths ranks : V} {height : Ordinal V}
variable (h : History cuts widths ranks height.val) (nonzero : (∅ : V) ∉ cuts)
variable (width : ∀ i ∈ height.val, (∅ : V) ∈ value widths i)
local notation "S" => posets h.graph
local notation "O" => orders h.graph
local notation "P[" i "]" => limitPoset S cuts i
local notation "R[" i "]" => limitOrder S O cuts i

/-- For a ground sequence with a fixed initial segment, union in the
remaining coordinates yields a common strengthening with the same initial
segment. The width and support bounds apply only above that segment. -/
theorem History.fuse_over_prefix {a b α : Ordinal V} (ab : a ≤ b) (bh : b ≤ height) (pop : IsNonempty α.val)
    (ordWidth : ∀ i ∈ height.val, IsOrdinal (value widths i))
    (atWidth : ∀ (i : Ordinal V) (ib : i < b), a ≤ i →
      let l := h.order_laws nonzero width i (le_of_lt (lt_of_lt_of_le ib bh))
      ∀ H : GroundGeneric (P[i.val]) (Refines (R[i.val])),
        letI := generic_extension_zf l.2.1 H l.1 l.2.2.1 l.2.2.2
        let j := checkEmbedding l.2.1 H l.1 l.2.2.1 l.2.2.2
        AdmitsUnions (j.map_ordinal _ (ordWidth _ (lt_of_lt_of_le ib bh))).toOrdinal (j.map_ordinal α.val α.ordinal).toOrdinal)
    (atCuts : ∀ c ∈ cuts, IsOrdinal c → c ⊆ b.val → ¬c ⊆ a.val → ∀ f ∈ c ^ α.val, ∃ β ∈ c, range f ⊆ β)
    {p s : V} (hp : p ∈ P[b.val]) (seq : s ∈ P[b.val] ^ α.val)
    (same : ∀ k ∈ α.val, (value s k) ↾ a.val = p ↾ a.val)
    (chain : ∀ k ∈ α.val, ∀ n ∈ k, Refines (R[b.val]) (value s k) (value s n)) :
    let g := fusion s b.val
    g ∈ P[b.val] ∧ g ↾ a.val = p ↾ a.val ∧ ∀ k ∈ α.val, Refines (R[b.val]) g (value s k) := by
  let g := fusion s b.val
  have fn := fusion_fn s b.val
  have entry (k : V) (hk : k ∈ α.val) := mem_limit.mp (mem_of_mem_functions seq (function_value_entry seq hk)).2
  have keep := fusion_agrees ab pop seq (mem_limit.mp hp).function same (fun k hk => (entry k hk).function)
  have supports := fusion_support ab seq (mem_limit.mp hp) keep atCuts
  have dom := domain_eq_of_mem_function seq
  let good (i : V) := i ∈ b.val → coordinate g i ∈ value S i ∧
    ∀ k ∈ α.val, Refines (value O i) (coordinate g i) (coordinate (value s k) i)
  have defined : ℒₛₑₜ-predicate[V] good := by unfold good coordinate Refines; definability
  have all : ∀ i : Ordinal V, good i.val := by
    apply transfinite_induction good defined
    intro i ih ib
    let ihgt := lt_of_lt_of_le ib bh
    by_cases early : i.val ∈ a.val
    · have sameAt (k : V) (hk : k ∈ α.val) : coordinate g i.val = coordinate (value s k) i.val :=
        (coordinate_restrict fn ab a.ordinal early).symm.trans
          ((congrArg (fun u : V => coordinate u i.val) (keep.trans (same k hk).symm)).trans
            (coordinate_restrict (entry k hk).function ab a.ordinal early))
      obtain ⟨k,hk⟩ := pop.nonempty
      refine ⟨(sameAt k hk).symm ▸ (entry k hk).legal _ ib,fun j hj => ?_⟩
      rw [sameAt j hj]
      exact (h.row_laws nonzero width _ ihgt).1 _ ((entry j hj).legal _ ib)
    · have low : i ≤ b := le_of_lt ib
      have ff := ClosedChoice.restriction_fn fn low
      have earlier (t : V) (ht : t ∈ i.val) := ih (i.ordinal.of_mem ht).toOrdinal ht (low t ht)
      have valid : Thread S cuts i.val (g ↾ i.val) := ⟨IsFunction.of_mem ff,domain_eq_of_mem_function ff,
        fun t ht => (coordinate_restrict fn low i.ordinal ht).symm ▸ (earlier t ht).1,supports.restrict fn low⟩
      let prev (k : V) := (value s k) ↾ i.val
      have below (k : V) (hk : k ∈ α.val) : Refines (R[i.val]) (g ↾ i.val) (prev k) := by
        apply (limitOrder_reads valid ((entry k hk).restrict low i.ordinal)).mpr
        intro t ht
        rw [coordinate_restrict fn low i.ordinal ht,coordinate_restrict (entry k hk).function low i.ordinal ht]
        exact (earlier t ht).2 k hk
      let γ := (ordWidth _ ihgt).toOrdinal
      let δ := value ranks i.val
      let A := rankLevyName (P[i.val]) (R[i.val]) (topThread i.val) γ.val δ
      have ps : value S i.val = successorPoset (P[i.val]) (R[i.val]) A := by rw [h.poset_at ihgt]; simp only [stageAt,kpair.π₁_kpair]; rfl
      have os : value O i.val = successorOrder (P[i.val]) (R[i.val]) A := by rw [h.order_at ihgt]; simp only [stageAt,kpair.π₂_kpair]; rfl
      have localStep (k : V) (hk : k ∈ α.val) := ps ▸ (entry k hk).legal _ ib
      have typed := column_function (i := i.val) dom (fun k hk =>
        ((successorPoset_reads (P[i.val]) (R[i.val]) A (prev k) _).mp (localStep k hk)).2.1)
      have atK (k : V) (hk : k ∈ α.val) := column_at (i := i.val) dom hk
      have law := h.order_laws nonzero width i (le_of_lt ihgt)
      have result := fuse_successor law.2.1 law.1 law.2.2.1 law.2.2.2 α γ δ (g ↾ i.val) (column s i.val)
        (mem_limit.mpr valid) typed prev (fun H _ => atWidth i ib (le_of_not_gt early) H)
        (fun k hk => (atK k hk).symm ▸ localStep k hk) below (fun j hj k kj => by
          rw [atK j hj,atK k (α.ordinal.toIsTransitive.transitive j hj k kj)]
          exact os ▸ (limitOrder_reads (entry j hj) (entry k (α.ordinal.toIsTransitive.transitive j hj k kj))).mp (chain j hj k kj) i.val ib)
      change coordinate g i.val ∈ value S i.val ∧ _
      rw [ps]
      have cg : coordinate g i.val = (⟨g ↾ i.val,⋃ˢ range (column s i.val)⟩ₖ : V) :=
        congrArg (fun x : V => (⟨g ↾ i.val,x⟩ₖ : V)) (fusion_at ib)
      refine ⟨cg.symm ▸ result.1,fun k hk => ?_⟩
      rw [os,cg]
      simpa only [coordinate,prev,atK k hk] using result.2 k hk
  have each (i : V) (hi : i ∈ b.val) := all (b.ordinal.of_mem hi).toOrdinal hi
  have final : Thread S cuts b.val g := ⟨IsFunction.of_mem fn,domain_eq_of_mem_function fn,
    fun i hi => (each i hi).1,supports⟩
  exact ⟨mem_limit.mpr final,keep,fun k hk => (limitOrder_reads final (entry k hk)).mpr fun i hi => (each i hi).2 k hk⟩

end OpenTuring.SetTheory.Forcing.Iteration
