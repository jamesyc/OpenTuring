module
public import OpenTuring.SetTheory.Coding.FormulaSyntax
public import OpenTuring.SetTheory.Coding.SetAssignments
public import OpenTuring.SetTheory.Recursion.FoundationSequences

@[expose] public section

open OpenTuring.SetTheory.Recursion (sequenceFromRelation)


open OpenTuring.SetTheory.Coding.FormulaWords (readsTupleDef)
namespace OpenTuring.SetTheory.Coding.SetAssignments

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

structure ReadsTuple (g labels values : V) : Prop where
  sequence : Seq values
  length : lh values = lh labels
  each : ∀ i ∈ lh labels, At E g (znth labels i) (znth values i)

theorem readsTuple_defines :
    Defined (fun v : Fin 3 → V => ReadsTuple (v 0) (v 1) (v 2)) readsTupleDef :=
  .mk fun v => by
    simp [readsTupleDef, seq.defined.iff, lh.defined.iff, znth.defined.iff, at_defines.iff]
    exact ⟨fun ⟨valid, length, reads⟩ => ⟨valid, length.symm, reads⟩,
      fun h => ⟨h.sequence, h.length.symm, h.each⟩⟩

theorem lookup_unique {d g label : V} (gU : g ∈ assignments d) (labelD : label ∈ d) :
    ∃! x, x ∈ d ∧ At E g label x := by
  let ops := OpenTuring.SetTheory.Coding.FoundationOperations.setOperations (V := V)
  obtain ⟨f, code⟩ := (is_map_iff_encodes ops).mp ((mem_universe d _).mp gU)
  let index : Domain E d := ⟨label, labelD⟩
  refine ⟨(f index).val, ⟨(f index).property, (code.at_iff index _).mpr rfl⟩, fun x value => ?_⟩
  exact ((code.at_iff index _).mp value.2).symm

theorem readsTuple_exists {d g labels : V} (gU : g ∈ assignments d) (sequence : Seq labels)
    (inDomain : range labels ⊆ d) :
    ∃ values, ReadsTuple g labels values ∧ range values ⊆ d := by
  let R (i x : V) := At E g (znth labels i) x
  have defR : ℒₛₑₜ-relation R := by
    have readings := At_definable (V := V)
    unfold R
    definability
  have existsEntry (i : V) (iIn : i ∈ lh labels) : ∃! x, x ∈ d ∧ R i x := by
    have index : znth labels i ∈ d := inDomain _ (mem_range_iff.mpr ⟨i, sequence.znth iIn⟩)
    exact lookup_unique gU index
  obtain ⟨values, seq, len, bounded, each⟩ :=
    sequenceFromRelation (isOrdinal_lh labels) defR existsEntry
  exact ⟨values, ⟨seq, len, each⟩, bounded⟩

theorem ReadsTuple.unique {d g labels values other : V} (gU : g ∈ assignments d) (sequence : Seq labels)
    (inDomain : range labels ⊆ d) (first : ReadsTuple g labels values) (second : ReadsTuple g labels other) :
    values = other := by
  apply Seq.lh_ext first.sequence second.sequence (first.length.trans second.length.symm)
  intro i x y xAt yAt
  have index : i ∈ lh labels := first.length ▸ first.sequence.lt_lh_of_mem xAt
  have xHit := first.each i index
  have yHit := second.each i index
  rw [first.sequence.znth_eq_of_mem xAt] at xHit
  rw [second.sequence.znth_eq_of_mem yAt] at yHit
  let ops := OpenTuring.SetTheory.Coding.FoundationOperations.setOperations (V := V)
  obtain ⟨f, code⟩ := (is_map_iff_encodes ops).mp ((mem_universe d _).mp gU)
  let label : Domain E d := ⟨znth labels i, inDomain _ (mem_range_iff.mpr ⟨i, sequence.znth index⟩)⟩
  exact ((code.at_iff label x).mp xHit).symm.trans ((code.at_iff label y).mp yHit)

theorem ReadsTuple.range_subset {d g labels values : V} (gU : g ∈ assignments d) (labelsSeq : Seq labels)
    (inDomain : range labels ⊆ d) (reads : ReadsTuple g labels values) : range values ⊆ d := by
  obtain ⟨other, chosen, bound⟩ := readsTuple_exists gU labelsSeq inDomain
  have same := reads.unique gU labelsSeq inDomain chosen
  exact same.symm ▸ bound

end OpenTuring.SetTheory.Coding.SetAssignments
