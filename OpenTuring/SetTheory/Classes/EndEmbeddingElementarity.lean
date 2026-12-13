module
public import OpenTuring.SetTheory.Recursion.FoundationSequences
public import OpenTuring.SetTheory.Classes.EndEmbeddingDefinitions
public import OpenTuring.SetTheory.Classes.FoundationElementarity

/-! An elementary graph stays elementary in a membership end extension.
Parameter tuples in the image lift along the embedding, even at nonstandard finite lengths. -/
public section


open OpenTuring.SetTheory.Recursion (seq_function_into)

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Coding.FormulaWords

namespace OpenTuring.SetTheory.MembershipEndEmbedding
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes
variable {V M : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (j : MembershipEndEmbedding V M)
local notation "f" => j.toEmbedding

private theorem lift_tuple {D : V} {t : M} (inside : t ∈ tupleUniverse (f D)) :
    ∃ p ∈ tupleUniverse D, t = f p :=
  (j.mem_image_iff _ _).mp ((j.map_tuple_universe D).symm ▸ inside)

private theorem reads_iff {g a b : V} (sa : Seq a) (sb : Seq b) :
    ReadsTuple (f g) (f a) (f b) ↔ ReadsTuple g a b := by
  constructor
  · intro h
    refine ⟨sb, j.toEmbedding.injective ((j.map_length b sb).trans (h.length.trans (j.map_length a sa).symm)), ?_⟩
    intro i hi
    have entry := h.each (f i) ((j.map_length a sa) ▸ (j.mem_iff _ _).mpr hi)
    rwa [← j.map_znth sa, ← j.map_znth sb, j.edge_iff] at entry
  · intro h
    refine ⟨j.map_seq b sb, (j.map_length b sb).symm.trans ((congrArg f h.length).trans (j.map_length a sa)), ?_⟩
    intro i hi
    obtain ⟨k, hk, rfl⟩ := (j.mem_image_iff _ _).mp ((j.map_length a sa).symm ▸ hi)
    rw [← j.map_znth sa, ← j.map_znth sb, j.edge_iff]
    exact h.each k hk

private theorem reads_range {A B g args images : M} (fn : g ∈ B ^ A)
    (reads : ReadsTuple g args images) : range images ⊆ B := by
  intro y hy
  obtain ⟨i, entry⟩ := mem_range_iff.mp hy
  have edge := reads.each i (reads.length ▸ reads.sequence.lt_lh_of_mem entry)
  rw [reads.sequence.znth_eq_of_mem entry] at edge
  exact (mem_of_mem_functions fn edge).2

/-- Transport coded elementarity of a set function, including all internally finite formulas
of the outer model. Numeric normalization supplies ground representatives for their codes. -/
theorem map_preservesSatisfaction {D B g : V} (fn : g ∈ B ^ D) (elementary : PreservesSatisfaction D B g) :
    PreservesSatisfaction (f D) (f B) (f g) := by
  intro w wf i hi args tuple images reads
  obtain ⟨u, hu, formed, len, arities, _, truth⟩ := normalize_formula_word wf
  obtain ⟨v, hv, rfl⟩ := (j.mem_image_iff _ _).mp (j.map_record_tuples.symm ▸ hu)
  have sv := ((mem_tupleUniverse _ _).mp hv).1
  have valid := (j.map_word_iff sv).mp formed
  obtain ⟨k, hk, rfl⟩ := (j.mem_image_iff _ _).mp ((j.map_length v sv).symm ▸ len.symm ▸ hi)
  have finite : lh args ∈ (ω : M) := tuple.2.1.symm ▸ (wf.2.2 _ hi).1
  obtain ⟨p, hp, rfl⟩ := j.lift_tuple ((mem_tupleUniverse _ _).mpr ⟨tuple.1, finite, tuple.2.2⟩)
  obtain ⟨q, hq, rfl⟩ := j.lift_tuple ((mem_tupleUniverse _ _).mpr
    ⟨reads.sequence, reads.length.symm ▸ finite, reads_range (j.map_function fn) reads⟩)
  obtain ⟨sp, _, bounds⟩ := (mem_tupleUniverse _ _).mp hp
  have sq := ((mem_tupleUniverse _ _).mp hq).1
  have size : lh p = nodeArity v k := j.toEmbedding.injective ((j.map_length p sp).trans
    (tuple.2.1.trans ((arities _ hi).symm.trans (j.map_arity sv k).symm)))
  have agree := elementary v valid k hk p ⟨sp, size, bounds⟩ q ((j.reads_iff sp sq).mp reads)
  exact (truth (f D) _ (f p)).symm.trans ((j.map_satisfies valid).trans
    (agree.trans ((j.map_satisfies valid).symm.trans (truth (f B) _ (f q)))))

/-- Coded elementarity of an image graph reflects to the ground. -/
theorem reflect_preservesSatisfaction {D B g : V} (elementary : PreservesSatisfaction (f D) (f B) (f g)) :
    PreservesSatisfaction D B g := by
  intro w wf i hi a tup b reads
  have lifted : Tuple (f D) (f a) (nodeArity (f w) (f i)) := by
    refine ⟨j.map_seq a tup.1, (j.map_length a tup.1).symm.trans ((congrArg f tup.2.1).trans
      (j.map_arity wf.1 i)), ?_⟩
    exact range_subset_of_mem_function (j.map_function (seq_function_into tup.1 tup.2.2))
  have agree := elementary (f w) ((j.map_word_iff wf.1).mpr wf) (f i)
    ((j.map_length w wf.1) ▸ (j.mem_iff _ _).mpr hi) (f a) lifted (f b)
    ((j.reads_iff tup.1 reads.sequence).mpr reads)
  exact (j.map_satisfies wf).symm.trans (agree.trans (j.map_satisfies wf))

end OpenTuring.SetTheory.MembershipEndEmbedding
