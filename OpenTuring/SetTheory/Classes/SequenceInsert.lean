module
public import OpenTuring.SetTheory.Coding.SetSequencePrepend
public import OpenTuring.SetTheory.Recursion.FoundationSequences
public import OpenTuring.SetTheory.Omega.OrderArithmetic

/-! Insert one argument at an internally numbered slot. The proof is
uniform over every natural number of the set-theoretic model. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.OmegaInterpretation (omega_succ_lt_succ)

open OpenTuring.SetTheory.Recursion (sequenceFromRelation)
namespace OpenTuring.SetTheory.Classes.SequenceInsert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
attribute [local instance] Classical.propDecidable

noncomputable def bump (cut i : V) : V := if i ∈ cut then i else succ i

instance bump_definable : ℒₛₑₜ-function₂[V] bump := by
  have defR : ℒₛₑₜ-relation₃ (fun z cut i : V => (i ∈ cut ∧ z = i) ∨ (i ∉ cut ∧ z = succ i)) := by definability
  exact defR.of_iff fun v => by
    change v 0 = bump (v 1) (v 2) ↔ _
    by_cases h : v 2 ∈ v 1 <;> simp [bump,h]

theorem bump_before {cut i : V} (h : i ∈ cut) : bump cut i = i := by simp [bump,h]
theorem bump_after {cut i : V} (h : i ∉ cut) : bump cut i = succ i := by simp [bump,h]
theorem bump_last (cut : V) : bump cut cut = succ cut := bump_after (mem_irrefl cut)

theorem bump_ne (cut i : V) (finite : cut ∈ (ω : V)) : bump cut i ≠ cut := by
  intro eq
  by_cases before : i ∈ cut
  · rw [bump_before before] at eq
    exact mem_irrefl cut (eq ▸ before)
  · rw [bump_after before] at eq
    exact before (eq ▸ mem_succ_self i)

theorem bump_injective {cut i j : V} (finite : cut ∈ (ω : V))
    (iNat : i ∈ (ω : V)) (jNat : j ∈ (ω : V)) (same : bump cut i = bump cut j) : i = j := by
  by_cases hi : i ∈ cut <;> by_cases hj : j ∈ cut
  · simpa [bump,hi,hj] using same
  · have eq : i = succ j := by simpa [bump,hi,hj] using same
    have below : j ∈ i := eq.symm ▸ mem_succ_self j
    exact (hj ((IsOrdinal.nat finite).toIsTransitive.transitive i hi j below)).elim
  · have eq : succ i = j := by simpa [bump,hi,hj] using same
    have below : i ∈ j := eq ▸ mem_succ_self i
    exact (hi ((IsOrdinal.nat finite).toIsTransitive.transitive j hj i below)).elim
  · have eq : succ i = succ j := by simpa [bump,hi,hj] using same
    rcases IsOrdinal.ω.trichotomy i iNat j jNat with lt|eq'|gt
    · exact (mem_irrefl (succ j) (eq ▸ omega_succ_lt_succ i j iNat jNat lt)).elim
    · exact eq'
    · exact (mem_irrefl (succ i) (eq.symm ▸ omega_succ_lt_succ j i jNat iNat gt)).elim

theorem bump_bounded {cut n i : V} (finite : n ∈ (ω : V)) (inside : i ∈ n) : bump cut i ∈ succ n := by
  by_cases before : i ∈ cut
  · rw [bump_before before]
    exact mem_succ_iff.mpr (.inr inside)
  · rw [bump_after before]
    exact omega_succ_lt_succ i n (IsTransitive.ω.transitive _ finite _ inside) finite inside

theorem slot_cases {cut n i : V} (cutNat : cut ∈ (ω : V)) (nNat : n ∈ (ω : V))
    (bound : cut ⊆ n) (inside : i ∈ succ n) : i = cut ∨ ∃ j ∈ n, i = bump cut j := by
  have iNat : i ∈ (ω : V) := IsTransitive.ω.transitive _ (ω_succ_closed nNat) _ inside
  rcases IsOrdinal.ω.trichotomy i iNat cut cutNat with before|same|after
  · exact .inr ⟨i,bound i before,(bump_before before).symm⟩
  · exact .inl same
  · rcases (cases_mem_succ_nat nNat).2 i inside with zero|⟨j,jn,eq⟩
    · exact (not_mem_empty (zero ▸ after)).elim
    · have notBefore : j ∉ cut := by
        intro before
        have cj : cut ∈ succ j := eq ▸ after
        rcases mem_succ_iff.mp cj with same|below
        · exact mem_irrefl cut (same ▸ before)
        · exact mem_irrefl cut ((IsOrdinal.nat cutNat).toIsTransitive.transitive j before cut below)
      exact .inr ⟨j,jn,eq.trans (bump_after notBefore).symm⟩

structure Inserts (cut value original result : V) : Prop where
  sequence : Seq result
  length : lh result = succ (lh original)
  inserted : znth result cut = value
  reads : ∀ i ∈ lh original, znth result (bump cut i) = znth original i

theorem inserts_definable (cut value : V) : ℒₛₑₜ-relation (Inserts cut value) := by
  have defR : ℒₛₑₜ-relation (fun s t : V => Seq t ∧ lh t = succ (lh s) ∧
      znth t cut = value ∧ ∀ i ∈ lh s, znth t (bump cut i) = znth s i) := by definability
  exact defR.of_iff fun _ => ⟨fun h => ⟨h.sequence,h.length,h.inserted,h.reads⟩,
    fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

theorem inserts_exists (cut value original : V) (cutNat : cut ∈ (ω : V))
    (nNat : lh original ∈ (ω : V)) (sequence : Seq original) (bound : cut ⊆ lh original) :
    ∃ result, Inserts cut value original result := by
  let R (i x : V) := (i = cut ∧ x = value) ∨ ∃ j ∈ lh original, i = bump cut j ∧ x = znth original j
  have defR : ℒₛₑₜ-relation R := by unfold R; definability
  let B : V := insert value (range original)
  have each (i : V) (inside : i ∈ succ (lh original)) : ∃! x, x ∈ B ∧ R i x := by
    have unique {x y : V} (hx : R i x) (hy : R i y) : x = y := by
      rcases hx with ⟨ic,rfl⟩|⟨j,jn,ij,rfl⟩ <;> rcases hy with ⟨same,rfl⟩|⟨k,kn,ik,rfl⟩
      · rfl
      · exact (bump_ne cut k cutNat (ik.symm.trans ic)).elim
      · exact (bump_ne cut j cutNat (ij.symm.trans same)).elim
      · exact congrArg (znth original) (bump_injective cutNat
          (IsTransitive.ω.transitive _ nNat _ jn) (IsTransitive.ω.transitive _ nNat _ kn) (ij.symm.trans ik))
    rcases slot_cases cutNat nNat bound inside with atCut|⟨j,jn,ij⟩
    · exact ⟨value,⟨mem_insert.mpr (.inl rfl),.inl ⟨atCut,rfl⟩⟩,fun _ h => unique h.2 (.inl ⟨atCut,rfl⟩)⟩
    · have read : znth original j ∈ range original := by
        exact mem_range_iff.mpr ⟨j,sequence.znth jn⟩
      exact ⟨znth original j,⟨mem_insert.mpr (.inr read),.inr ⟨j,jn,ij,rfl⟩⟩,
        fun _ h => unique h.2 (.inr ⟨j,jn,ij,rfl⟩)⟩
  obtain ⟨result,seq,len,_,reads⟩ := sequenceFromRelation (IsOrdinal.nat (ω_succ_closed nNat)) defR each
  have cutIn : cut ∈ succ (lh original) := by
    letI := IsOrdinal.nat cutNat
    letI := IsOrdinal.nat nNat
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp bound)
  refine ⟨result,seq,len,?_,?_⟩
  · rcases reads cut cutIn with ⟨_,eq⟩|⟨j,_,same,_⟩
    · exact eq
    · exact (bump_ne cut j cutNat same.symm).elim
  · intro i hi
    rcases reads (bump cut i) (bump_bounded nNat hi) with ⟨same,_⟩|⟨j,hj,same,eq⟩
    · exact (bump_ne cut i cutNat same).elim
    · have ij := bump_injective cutNat (IsTransitive.ω.transitive _ nNat _ hi)
        (IsTransitive.ω.transitive _ nNat _ hj) same
      exact eq.trans (congrArg (znth original) ij.symm)

theorem Inserts.tuple {d cut value s t n : V} (inserted : Inserts cut value s t)
    (cutNat : cut ∈ (ω : V)) (nNat : n ∈ (ω : V)) (bound : cut ⊆ n)
    (tuple : Tuple d s n) (valueIn : value ∈ d) : Tuple d t (succ n) := by
  refine ⟨inserted.sequence,inserted.length.trans (congrArg succ tuple.2.1),?_⟩
  intro x hx
  obtain ⟨i,read⟩ := mem_range_iff.mp hx
  have inside : i ∈ succ n := (inserted.length.trans (congrArg succ tuple.2.1)) ▸ inserted.sequence.lt_lh_of_mem read
  have value := inserted.sequence.znth_eq_of_mem read
  rcases slot_cases cutNat nNat bound inside with rfl|⟨j,jn,rfl⟩
  · exact (value.symm.trans inserted.inserted).symm ▸ valueIn
  · have jIn : j ∈ lh s := tuple.2.1.symm ▸ jn
    exact (value.symm.trans (inserted.reads j jIn)).symm ▸ tuple.2.2 _ (mem_range_iff.mpr ⟨j,tuple.1.znth jIn⟩)

theorem append_read {s i : V} (sequence : Seq s) (inside : i ∈ lh s) (x : V) :
    znth (s ⁀' x) i = znth s i :=
  (sequence.seqCons x).znth_eq_of_mem ((Seq.mem_seqCons_iff_of_lt inside).mpr (sequence.znth inside))

theorem append_last {s : V} (sequence : Seq s) (x : V) : znth (s ⁀' x) (lh s) = x :=
  (sequence.seqCons x).znth_eq_of_mem (Seq.mem_seqCons s x)

theorem insert_last (s value : V) (sequence : Seq s) : Inserts (lh s) value s (s ⁀' value) := by
  refine ⟨sequence.seqCons value,sequence.lh_seqCons value,append_last sequence value,?_⟩
  intro i inside
  rw [bump_before inside]
  exact append_read sequence inside value

theorem Inserts.append {cut value s t : V} (inserted : Inserts cut value s t)
    (cutNat : cut ∈ (ω : V)) (nNat : lh s ∈ (ω : V)) (sequence : Seq s)
    (bound : cut ⊆ lh s) (x : V) : Inserts cut value (s ⁀' x) (t ⁀' x) := by
  have cutIn : cut ∈ lh t := by
    rw [inserted.length]
    letI := IsOrdinal.nat cutNat
    letI := IsOrdinal.nat nNat
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp bound)
  refine ⟨inserted.sequence.seqCons x,?_,(append_read inserted.sequence cutIn x).trans inserted.inserted,?_⟩
  · rw [inserted.sequence.lh_seqCons,sequence.lh_seqCons,inserted.length]
  · intro i inside
    rw [sequence.lh_seqCons] at inside
    rcases mem_succ_iff.mp inside with rfl|earlier
    · have outside : lh s ∉ cut := fun h => mem_irrefl (lh s) (bound _ h)
      rw [bump_after outside,←inserted.length,append_last inserted.sequence,append_last sequence]
    · have shifted : bump cut i ∈ lh t := inserted.length.symm ▸ bump_bounded nNat earlier
      rw [append_read inserted.sequence shifted,append_read sequence earlier,inserted.reads i earlier]

end OpenTuring.SetTheory.Classes.SequenceInsert
