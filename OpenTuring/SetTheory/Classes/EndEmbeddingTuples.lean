module
public import OpenTuring.SetTheory.Recursion.FoundationSequences
public import OpenTuring.SetTheory.Graphs.EndEmbedding
public import OpenTuring.SetTheory.Coding.TupleHistories

/-! Membership end embeddings preserve the set of all internally finite parameter tuples. -/
@[expose] public section



open OpenTuring.SetTheory.Coding.FormulaWords (tupleUniverse_eq_histories)

open OpenTuring.SetTheory.Recursion (seq_function_into)

open OpenTuring.SetTheory.Coding.FormulaWords
namespace OpenTuring.SetTheory.MembershipEndEmbedding

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (j : MembershipEndEmbedding V W)
local notation "f" => j.toEmbedding

theorem map_seq (s : V) (hs : Seq s) : Seq (f s) := by
  have fn := j.map_function (seq_function_into hs (subset_refl (range s)))
  exact ⟨IsFunction.of_mem fn, f (lh s), domain_eq_of_mem_function fn, j.map_ordinal _ (isOrdinal_lh s)⟩

theorem map_length (s : V) (hs : Seq s) : f (lh s) = lh (f s) :=
  ((j.map_seq s hs).lh_eq_of (domain_eq_of_mem_function (j.map_function (seq_function_into hs (subset_refl (range s)))))).symm

theorem map_cons (s a : V) (hs : Seq s) : f (s ⁀' a) = f s ⁀' f a := by
  simp only [seqCons,j.map_insert,j.map_kpair,j.map_length s hs]

/-- All finite histories on an old set are old. Induction in the target
uses the image of the ground's tuple universe as its bounding set. -/
theorem map_tuple_universe (A : V) : f (tupleUniverse A) = tupleUniverse (f A) := by
  apply mem_ext_iff.mpr
  intro s
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := (j.mem_image_iff _ _).mp h
    rw [tupleUniverse_eq_histories,mem_historySpace] at ht ⊢
    obtain ⟨n,hn,fn⟩ := ht
    exact ⟨f n,j.map_omega ▸ (j.mem_iff _ _).mpr hn,j.map_function fn⟩
  · intro h
    let P (n : W) := ∀ t ∈ (f A) ^ n, t ∈ f (tupleUniverse A)
    have ordinals : ∀ n ∈ (ω : W), P n := by
      have defP : ℒₛₑₜ-predicate[W] P := by unfold P; definability
      apply naturalNumber_induction P defP
      · intro t ht
        have empty : t = ∅ := subset_antisymm (by simpa only [zero_def,empty_prod] using subset_prod_of_mem_function ht) (empty_subset _)
        rw [empty,← j.map_empty,j.mem_iff,mem_tupleUniverse]
        simp
      · intro n hn prior t fn
        letI : IsOrdinal n := IsOrdinal.nat hn
        have seq : Seq t := ⟨IsFunction.of_mem fn, SetTheory.succ n,domain_eq_of_mem_function fn,inferInstance⟩
        have len : lh t = SetTheory.succ n := seq.lh_eq_of (domain_eq_of_mem_function fn)
        have sub : n ⊆ lh t := by rw [len]; exact fun _ hz => mem_succ_iff.mpr (.inr hz)
        let p := t ↾ n
        have ps : Seq p := seq.restrict sub
        have pl : lh p = n := seq.lh_restrict sub
        have bounded : range p ⊆ f A := by
          intro b hb
          obtain ⟨a,edge⟩ := mem_range_iff.mp hb
          exact (mem_of_mem_functions fn (kpair_mem_restrict_iff.mp edge).1).2
        have prev := prior p (pl ▸ seq_function_into ps bounded)
        obtain ⟨old,hOld,equal⟩ := (j.mem_image_iff _ _).mp prev
        have last := seq.znth (len.symm ▸ mem_succ_self n)
        obtain ⟨a,ha,eq⟩ := (j.mem_image_iff _ A).mp (mem_of_mem_functions fn last).2
        obtain ⟨os,finite,small⟩ := (mem_tupleUniverse _ _).mp hOld
        have appended : old ⁀' a ∈ tupleUniverse A := by
          refine (mem_tupleUniverse _ _).mpr ⟨os.seqCons a,(os.lh_seqCons a).symm ▸ ω_succ_closed finite,?_⟩
          intro z hz
          obtain ⟨u,edge⟩ := mem_range_iff.mp hz
          rcases kpair_mem_seqCons_iff.mp edge with h | h
          · exact h.2.symm ▸ ha
          · exact small _ (mem_range_of_kpair_mem h)
        have rebuild : p ⁀' znth t n = t := by
          apply (ps.seqCons _).eq_of_eq_of_subset seq (by rw [ps.lh_seqCons,pl,len])
          intro v hv
          rcases mem_insert.mp hv with rfl | held
          · exact pl.symm ▸ last
          · exact (mem_restrict_iff.mp held).1
        have image : f (old ⁀' a) = t := by rw [j.map_cons _ _ os,← equal,← eq]; exact rebuild
        exact (j.mem_image_iff t _).mpr ⟨_,appended,image.symm⟩
    rw [tupleUniverse_eq_histories,mem_historySpace] at h
    obtain ⟨n,hn,fn⟩ := h
    exact ordinals n hn s fn

end OpenTuring.SetTheory.MembershipEndEmbedding
