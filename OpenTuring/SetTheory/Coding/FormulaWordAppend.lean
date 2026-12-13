module
public import OpenTuring.SetTheory.Recursion.FoundationSequenceConcat
public import OpenTuring.SetTheory.Coding.FormulaWordConstructors

/-! Copy an arbitrary internal formula word behind another word, rebasing
its node references while preserving every arity and truth value. -/
@[expose] public section

open OpenTuring.SetTheory.Recursion (sequenceFromFunction)


open OpenTuring.SetTheory.Coding.FormulaWords
namespace OpenTuring.SetTheory.Coding.FormulaWords.WordAppend
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion
open OpenTuring.OmegaInterpretation (add add_mem_omega add_lt_add_left subset_add ofNat_injective)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
attribute [local instance] Classical.propDecidable

def hasChild (tag : V) := tag = SetTheory.ofNat 3 ∨ tag = SetTheory.ofNat 4 ∨ tag = SetTheory.ofNat 5

noncomputable def entry (offset word i : V) : V :=
  nodeRecord (nodeArity word i) (nodeKind word i)
    (if hasChild (nodeKind word i) then add offset (firstOperand word i) else firstOperand word i)
    (if nodeKind word i = SetTheory.ofNat 3 then add offset (secondOperand word i) else secondOperand word i)

private theorem entry_defined (offset word : V) : ℒₛₑₜ-function₁ (entry offset word) := by
  letI := nodeArity_defined (V := V)
  letI := nodeKind_defined (V := V)
  letI := firstOperand_defined (V := V)
  letI := secondOperand_defined (V := V)
  let first (i : V) := if hasChild (nodeKind word i) then add offset (firstOperand word i) else firstOperand word i
  let second (i : V) := if nodeKind word i = SetTheory.ofNat 3 then add offset (secondOperand word i) else secondOperand word i
  have firstDef : ℒₛₑₜ-function₁ first := by
    have rel : ℒₛₑₜ-relation (fun z i : V =>
        (hasChild (nodeKind word i) ∧ z = add offset (firstOperand word i)) ∨
        (¬hasChild (nodeKind word i) ∧ z = firstOperand word i)) := by unfold hasChild; definability
    exact rel.of_iff fun v => by
      change v 0 = first (v 1) ↔ _
      by_cases h : hasChild (nodeKind word (v 1)) <;> simp [first,h]
  have secondDef : ℒₛₑₜ-function₁ second := by
    have rel : ℒₛₑₜ-relation (fun z i : V =>
        (nodeKind word i = SetTheory.ofNat 3 ∧ z = add offset (secondOperand word i)) ∨
        (nodeKind word i ≠ SetTheory.ofNat 3 ∧ z = secondOperand word i)) := by definability
    exact rel.of_iff fun v => by
      change v 0 = second (v 1) ↔ _
      by_cases h : nodeKind word (v 1) = SetTheory.ofNat 3 <;> simp [second,h]
  have defR : ℒₛₑₜ-function₁ (fun i : V => nodeRecord (nodeArity word i) (nodeKind word i) (first i) (second i)) := by
    unfold nodeRecord
    definability
  exact defR

structure Appends (left right whole : V) : Prop where
  sequence : Seq whole
  length : lh whole = add (lh left) (lh right)
  front : FormulaPrefix left whole
  entries : ∀ i ∈ lh right, znth whole (add (lh left) i) = entry (lh left) right i

theorem exists_append {left right : V} (lw : IsFormulaWord left) (rw : IsFormulaWord right) :
    ∃ whole, Appends left right whole := by
  obtain ⟨shifted,shiftSeq,shiftLen,shiftEntries⟩ :=
    sequenceFromFunction (isOrdinal_lh right) (entry (lh left) right) (entry_defined (lh left) right)
  obtain ⟨whole,joined⟩ := appendedSetPrefix_exists lw.1 lw.2.1 shifted (lh right) rw.2.1
  refine ⟨whole,joined.sequence,joined.length,⟨?_,joined.first⟩,?_⟩
  · rw [joined.length]
    exact subset_add _ _ rw.2.1
  · intro i hi
    exact (joined.last i hi).trans (shiftEntries i hi)

theorem Appends.fields {left right whole i : V} (compiled : Appends left right whole) (inside : i ∈ lh right) :
    nodeArity whole (add (lh left) i) = nodeArity right i ∧
    nodeKind whole (add (lh left) i) = nodeKind right i ∧
    firstOperand whole (add (lh left) i) =
      (if hasChild (nodeKind right i) then add (lh left) (firstOperand right i) else firstOperand right i) ∧
    secondOperand whole (add (lh left) i) =
      (if nodeKind right i = SetTheory.ofNat 3 then add (lh left) (secondOperand right i) else secondOperand right i) :=
  nodeRecord_fields (compiled.entries i inside)

theorem Appends.node {left right whole i : V} (compiled : Appends left right whole)
    (lw : IsFormulaWord left) (rw : IsFormulaWord right) (inside : i ∈ lh right) :
    IsFormulaNode whole (add (lh left) i) := by
  have fields := compiled.fields inside
  have formation := rw.2.2 i inside
  have iNat : i ∈ (ω : V) := IsTransitive.ω.transitive _ rw.2.1 _ inside
  have prior (j : V) (before : j ∈ i) : nodeArity whole (add (lh left) j) = nodeArity right j :=
    (compiled.fields ((isOrdinal_lh right).toIsTransitive.transitive _ inside _ before)).1
  have below (j : V) (before : j ∈ i) : add (lh left) j ∈ add (lh left) i :=
    add_lt_add_left j i (lh left) (IsTransitive.ω.transitive _ iNat _ before) iNat lw.2.1 before
  unfold IsFormulaNode
  rw [fields.1,fields.2.1,fields.2.2.1,fields.2.2.2]
  refine ⟨formation.1,?_⟩
  rcases formation.2 with ⟨op,a,b⟩|⟨op,a,b⟩|op|⟨op,a,b,aa,bb⟩|⟨op,a,aa⟩|⟨op,a,b,aa⟩
  · change nodeKind right i = SetTheory.ofNat 0 at op
    simp only [op,hasChild,(ofNat_injective (V := V)).eq_iff]
    exact .inl ⟨rfl,a,b⟩
  · change nodeKind right i = SetTheory.ofNat 1 at op
    simp only [op,hasChild,(ofNat_injective (V := V)).eq_iff]
    exact .inr (.inl ⟨rfl,a,b⟩)
  · exact .inr (.inr (.inl op))
  · have child : hasChild (nodeKind right i) := .inl op
    change nodeKind right i = SetTheory.ofNat 3 at op
    rw [ite_eq_left child,ite_eq_left op]
    exact .inr (.inr (.inr (.inl ⟨op,below _ a,below _ b,(prior _ a).trans aa,(prior _ b).trans bb⟩)))
  · have child : hasChild (nodeKind right i) := .inr (.inl op)
    have notImp : nodeKind right i ≠ SetTheory.ofNat 3 := by
      change nodeKind right i = SetTheory.ofNat 4 at op
      rw [op]
      exact fun h => by have := ofNat_injective (V := V) h; contradiction
    rw [ite_eq_left child,ite_eq_right notImp]
    exact .inr (.inr (.inr (.inr (.inl ⟨op,below _ a,(prior _ a).trans aa⟩))))
  · have child : hasChild (nodeKind right i) := .inr (.inr op)
    have notImp : nodeKind right i ≠ SetTheory.ofNat 3 := by
      change nodeKind right i = SetTheory.ofNat 5 at op
      rw [op]
      exact fun h => by have := ofNat_injective (V := V) h; contradiction
    rw [ite_eq_left child,ite_eq_right notImp]
    exact .inr (.inr (.inr (.inr (.inr ⟨op,below _ a,b,(prior _ a).trans aa⟩))))

theorem Appends.formed {left right whole : V} (compiled : Appends left right whole)
    (lw : IsFormulaWord left) (rw : IsFormulaWord right) : IsFormulaWord whole := by
  refine ⟨compiled.sequence,compiled.length.symm ▸ add_mem_omega _ _ lw.2.1 rw.2.1,?_⟩
  intro i hi
  rw [compiled.length] at hi
  rcases add_interval _ _ rw.2.1 i hi with first|⟨j,jr,rfl⟩
  · exact compiled.front.transfersNode first (lw.2.2 i first)
  · exact compiled.node lw rw jr

theorem Appends.inside {left right whole i : V} (compiled : Appends left right whole)
    (lw : IsFormulaWord left) (rw : IsFormulaWord right) (inside : i ∈ lh right) :
    add (lh left) i ∈ lh whole := compiled.length.symm ▸ add_lt_add_left _ _ _
      (IsTransitive.ω.transitive _ rw.2.1 _ inside) rw.2.1 lw.2.1 inside

private theorem truth_defined (d offset right oldTable newTable : V) :
    ℒₛₑₜ-predicate (fun i => i ∈ lh right → ∀ args, Tuple d args (nodeArity right i) →
      (args ∈ znth oldTable i ↔ args ∈ znth newTable (add offset i))) := by
  letI := nodeArity_defined (V := V)
  letI := tuple_defines (V := V) |>.to_definable
  definability

theorem Appends.satisfaction {left right whole d i args : V} (compiled : Appends left right whole)
    (lw : IsFormulaWord left) (rw : IsFormulaWord right) (inside : i ∈ lh right)
    (tuple : Tuple d args (nodeArity right i)) :
    Satisfies d right i args ↔ Satisfies d whole (add (lh left) i) args := by
  obtain ⟨oldTable,old⟩ := evaluation_exists d rw
  obtain ⟨newTable,new⟩ := evaluation_exists d (compiled.formed lw rw)
  have each : ∀ j : Ordinal V, j.val ∈ lh right → ∀ args, Tuple d args (nodeArity right j.val) →
      (args ∈ znth oldTable j.val ↔ args ∈ znth newTable (add (lh left) j.val)) := by
    apply transfinite_induction _ (truth_defined d (lh left) right oldTable newTable)
    intro j earlier ij params paramTuple
    have fields := compiled.fields ij
    have formation := rw.2.2 j.val ij
    have higher (k : V) (kj : k ∈ j.val) := (isOrdinal_lh right).toIsTransitive.transitive _ ij _ kj
    have prior (k : V) (kj : k ∈ j.val) := earlier (IsOrdinal.of_mem kj).toOrdinal kj (higher k kj)
    rw [old.on_tuple rw ij paramTuple,new.on_tuple (compiled.formed lw rw) (compiled.inside lw rw ij)
      (fields.1.symm ▸ paramTuple)]
    rcases formation.2 with ⟨op,a,b⟩|⟨op,a,b⟩|op|⟨op,a,b,aa,bb⟩|⟨op,a,aa⟩|⟨op,a,b,aa⟩
    · rw [NodeSatisfies.atomic_mem op,NodeSatisfies.atomic_mem (fields.2.1.trans op),fields.2.2.1,fields.2.2.2]
      change nodeKind right j.val = SetTheory.ofNat 0 at op
      simp [hasChild,op,(ofNat_injective (V := V)).eq_iff]
    · rw [NodeSatisfies.atomic_eq op,NodeSatisfies.atomic_eq (fields.2.1.trans op),fields.2.2.1,fields.2.2.2]
      change nodeKind right j.val = SetTheory.ofNat 1 at op
      simp [hasChild,op,(ofNat_injective (V := V)).eq_iff]
    · rw [NodeSatisfies.falsity op,NodeSatisfies.falsity (fields.2.1.trans op)]
    · change nodeKind right j.val = SetTheory.ofNat 3 at op
      rw [NodeSatisfies.implication op,NodeSatisfies.implication (fields.2.1.trans op),fields.2.2.1,fields.2.2.2,
        ite_eq_left (show hasChild (nodeKind right j.val) from .inl op),ite_eq_left op]
      exact (prior _ a params (aa.symm ▸ paramTuple)).imp (prior _ b params (bb.symm ▸ paramTuple))
    · rw [NodeSatisfies.existential op,NodeSatisfies.existential (fields.2.1.trans op),fields.2.2.1,
        ite_eq_left (show hasChild (nodeKind right j.val) from .inr (.inl op))]
      exact exists_congr fun x => and_congr_right fun xd => prior _ a _ (aa.symm ▸ paramTuple.append xd)
    · rw [NodeSatisfies.boundedExistential op,NodeSatisfies.boundedExistential (fields.2.1.trans op),fields.2.2.1,fields.2.2.2,
        ite_eq_left (show hasChild (nodeKind right j.val) from .inr (.inr op))]
      have notImp : nodeKind right j.val ≠ SetTheory.ofNat 3 := by
        change nodeKind right j.val = SetTheory.ofNat 5 at op
        rw [op]
        exact fun h => by have := ofNat_injective (V := V) h; contradiction
      rw [ite_eq_right notImp]
      exact exists_congr fun x => and_congr_right fun xd => and_congr_right fun _ =>
        prior _ a _ (aa.symm ▸ paramTuple.append xd)
  rw [Satisfies.iff_mem rw old,Satisfies.iff_mem (compiled.formed lw rw) new]
  letI := isOrdinal_lh right
  exact each (IsOrdinal.of_mem inside).toOrdinal inside args tuple

end OpenTuring.SetTheory.Coding.FormulaWords.WordAppend
