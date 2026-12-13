module
public import OpenTuring.SetTheory.Classes.SequenceInsert
public import OpenTuring.SetTheory.Classes.FoundationElementarity

@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation
namespace OpenTuring.SetTheory.Classes.TupleSplit
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes
open SequenceInsert

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem split {d s n : V} (tuple : Tuple d s (succ n)) (nNat : n ∈ (ω : V)) :
    ∃ u, Tuple d u n ∧ ∃ x ∈ d, s = u ⁀' x := by
  letI := IsOrdinal.nat nNat
  have bound : n ⊆ lh s := tuple.2.1.symm ▸ (fun i hi => mem_succ_iff.mpr (.inr hi))
  have before : n ∈ lh s := tuple.2.1.symm ▸ mem_succ_self n
  have prefixSeq := tuple.1.restrict bound
  have prefixLen := tuple.1.lh_restrict bound
  refine ⟨s ↾ n,⟨prefixSeq,prefixLen,?_⟩,znth s n,?_,?_⟩
  · intro x hx
    obtain ⟨i,edge⟩ := mem_range_iff.mp hx
    exact tuple.2.2 x (mem_range_iff.mpr ⟨i,restrict_subset s n _ edge⟩)
  · exact tuple.2.2 _ (mem_range_iff.mpr ⟨n,tuple.1.znth before⟩)
  · apply Eq.symm
    apply (prefixSeq.seqCons (znth s n)).eq_of_eq_of_subset tuple.1
      ((prefixSeq.lh_seqCons _).trans ((congrArg succ prefixLen).trans tuple.2.1.symm))
    intro p member
    rcases mem_insert.mp member with rfl|old
    · rw [prefixLen]
      exact tuple.1.znth before
    · exact restrict_subset s n _ old

theorem unappend {g s t x y : V} (ss : Seq s) (ts : Seq t) (length : lh t = lh s)
    (reads : ReadsTuple g (s ⁀' x) (t ⁀' y)) :
    ReadsTuple g s t ∧ ⟨x,y⟩ₖ ∈ g := by
  refine ⟨⟨ts,length,?_⟩,?_⟩
  · intro i hi
    have newIn : i ∈ lh (s ⁀' x) := (ss.lh_seqCons x).symm ▸ mem_succ_iff.mpr (.inr hi)
    have entry := reads.each i newIn
    rwa [append_read ss hi,append_read ts (length.symm ▸ hi)] at entry
  · have newIn : lh s ∈ lh (s ⁀' x) := (ss.lh_seqCons x).symm ▸ mem_succ_self (lh s)
    have entry := reads.each (lh s) newIn
    rw [append_last ss] at entry
    rwa [←length,append_last ts] at entry

theorem reads_append {g s t x y : V} (reads : ReadsTuple g s t)
    (ss : Seq s) (entry : ⟨x,y⟩ₖ ∈ g) : ReadsTuple g (s ⁀' x) (t ⁀' y) := by
  refine ⟨reads.sequence.seqCons y, ?_, ?_⟩
  · rw [reads.sequence.lh_seqCons, ss.lh_seqCons, reads.length]
  · intro i inside
    rw [ss.lh_seqCons] at inside
    rcases mem_succ_iff.mp inside with rfl | earlier
    · rw [append_last ss, ← reads.length, append_last reads.sequence]
      exact entry
    · rw [append_read ss earlier, append_read reads.sequence (reads.length.symm ▸ earlier)]
      exact reads.each i earlier

end OpenTuring.SetTheory.Classes.TupleSplit
