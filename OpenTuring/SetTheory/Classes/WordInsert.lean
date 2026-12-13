module
public import OpenTuring.SetTheory.Classes.SequenceInsert
public import OpenTuring.SetTheory.Coding.FormulaWordConstructors

@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Recursion (sequenceFromFunction)
namespace OpenTuring.SetTheory.Classes.WordInsert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Recursion
open SequenceInsert

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
attribute [local instance] Classical.propDecidable

def atomicKind (k : V) := k = SetTheory.ofNat 0 ∨ k = SetTheory.ofNat 1

noncomputable def entry (cut word i : V) : V :=
  nodeRecord (succ (nodeArity word i)) (nodeKind word i)
    (if atomicKind (nodeKind word i) then bump cut (firstOperand word i) else firstOperand word i)
    (if atomicKind (nodeKind word i) ∨ nodeKind word i = SetTheory.ofNat 5
      then bump cut (secondOperand word i) else secondOperand word i)

private theorem entry_definable (cut word : V) : ℒₛₑₜ-function₁ (entry cut word) := by
  letI := nodeArity_defined (V := V)
  letI := nodeKind_defined (V := V)
  letI := firstOperand_defined (V := V)
  letI := secondOperand_defined (V := V)
  let left (i : V) := if atomicKind (nodeKind word i) then bump cut (firstOperand word i) else firstOperand word i
  let right (i : V) := if atomicKind (nodeKind word i) ∨ nodeKind word i = SetTheory.ofNat 5
    then bump cut (secondOperand word i) else secondOperand word i
  have leftDef : ℒₛₑₜ-function₁ left := by
    have relation : ℒₛₑₜ-relation (fun z i : V =>
        (atomicKind (nodeKind word i) ∧ z = bump cut (firstOperand word i)) ∨
        (¬atomicKind (nodeKind word i) ∧ z = firstOperand word i)) := by unfold atomicKind; definability
    exact relation.of_iff fun v => by
      change v 0 = left (v 1) ↔ _
      by_cases h : atomicKind (nodeKind word (v 1)) <;> simp [left,h]
  have rightDef : ℒₛₑₜ-function₁ right := by
    have relation : ℒₛₑₜ-relation (fun z i : V =>
        ((atomicKind (nodeKind word i) ∨ nodeKind word i = SetTheory.ofNat 5) ∧ z = bump cut (secondOperand word i)) ∨
        (¬(atomicKind (nodeKind word i) ∨ nodeKind word i = SetTheory.ofNat 5) ∧ z = secondOperand word i)) := by
      unfold atomicKind
      definability
    exact relation.of_iff fun v => by
      change v 0 = right (v 1) ↔ _
      by_cases h : atomicKind (nodeKind word (v 1)) ∨ nodeKind word (v 1) = SetTheory.ofNat 5 <;> simp [right,h]
  have result : ℒₛₑₜ-function₁ (fun i : V => nodeRecord (succ (nodeArity word i)) (nodeKind word i) (left i) (right i)) := by
    unfold nodeRecord
    definability
  exact result

structure InsertsWord (cut word translated : V) : Prop where
  sequence : Seq translated
  length : lh translated = lh word
  entries : ∀ i ∈ lh word, znth translated i = entry cut word i

theorem insertsWord_exists (cut word : V) : ∃ translated, InsertsWord cut word translated := by
  obtain ⟨s,seq,len,entries⟩ := sequenceFromFunction (isOrdinal_lh word) (entry cut word) (entry_definable cut word)
  exact ⟨s,seq,len,entries⟩

theorem InsertsWord.fields {cut word translated i : V} (compiled : InsertsWord cut word translated)
    (inside : i ∈ lh word) :
    nodeArity translated i = succ (nodeArity word i) ∧ nodeKind translated i = nodeKind word i ∧
    firstOperand translated i = (if atomicKind (nodeKind word i) then bump cut (firstOperand word i) else firstOperand word i) ∧
    secondOperand translated i = (if atomicKind (nodeKind word i) ∨ nodeKind word i = SetTheory.ofNat 5
      then bump cut (secondOperand word i) else secondOperand word i) := nodeRecord_fields (compiled.entries i inside)

theorem InsertsWord.atom {cut word translated i tag : V} (compiled : InsertsWord cut word translated)
    (inside : i ∈ lh word) (op : nodeKind word i = tag) (atom : tag = 0 ∨ tag = 1) :
    nodeKind translated i = tag ∧ firstOperand translated i = bump cut (firstOperand word i) ∧
      secondOperand translated i = bump cut (secondOperand word i) := by
  have atom' : atomicKind (nodeKind word i) := atom.imp (op.trans ·) (op.trans ·)
  exact ⟨(compiled.fields inside).2.1.trans op,
    by simpa only [atom',ite_true] using (compiled.fields inside).2.2.1,
    by simpa only [atom',true_or,ite_true] using (compiled.fields inside).2.2.2⟩

theorem InsertsWord.other {cut word translated i tag : V} (compiled : InsertsWord cut word translated)
    (inside : i ∈ lh word) (op : nodeKind word i = tag) (regular : tag = 2 ∨ tag = 3 ∨ tag = 4) :
    nodeKind translated i = tag ∧ firstOperand translated i = firstOperand word i ∧
      secondOperand translated i = secondOperand word i := by
  rcases regular with rfl|rfl|rfl
  all_goals
    first | change nodeKind word i = SetTheory.ofNat 2 at op
          | change nodeKind word i = SetTheory.ofNat 3 at op
          | change nodeKind word i = SetTheory.ofNat 4 at op
    exact ⟨(compiled.fields inside).2.1.trans op,
      by simpa [atomicKind,op,(ofNat_injective (V := V)).eq_iff] using (compiled.fields inside).2.2.1,
      by simpa [atomicKind,op,(ofNat_injective (V := V)).eq_iff] using (compiled.fields inside).2.2.2⟩

theorem InsertsWord.bounded {cut word translated i : V} (compiled : InsertsWord cut word translated)
    (inside : i ∈ lh word) (op : nodeKind word i = 5) :
    nodeKind translated i = 5 ∧ firstOperand translated i = firstOperand word i ∧
      secondOperand translated i = bump cut (secondOperand word i) := by
  change nodeKind word i = SetTheory.ofNat 5 at op
  exact ⟨(compiled.fields inside).2.1.trans op,
    by simpa [atomicKind,op,(ofNat_injective (V := V)).eq_iff] using (compiled.fields inside).2.2.1,
    by simpa [atomicKind,op,(ofNat_injective (V := V)).eq_iff] using (compiled.fields inside).2.2.2⟩

theorem InsertsWord.wellFormed {cut word translated : V} (compiled : InsertsWord cut word translated)
    (wf : IsFormulaWord word) : IsFormulaWord translated := by
  refine ⟨compiled.sequence,compiled.length.symm ▸ wf.2.1,fun i available => ?_⟩
  have inside : i ∈ lh word := compiled.length ▸ available
  have old := wf.2.2 i inside
  have arity := (compiled.fields inside).1
  have earlier (x : V) (before : x ∈ i) : x ∈ lh word :=
    (isOrdinal_lh word).toIsTransitive.transitive i inside x before
  have moveSlot (k : V) (pos : k ∈ nodeArity word i) : bump cut k ∈ nodeArity translated i :=
    arity.symm ▸ bump_bounded old.1 pos
  have stages (j : V) (prior : j ∈ i) : nodeArity translated j = succ (nodeArity word j) :=
    (compiled.fields (earlier j prior)).1
  refine ⟨arity.symm ▸ ω_succ_closed old.1,?_⟩
  rcases old.2 with ⟨mem,x,y⟩|⟨eq,x,y⟩|bot|⟨imp,x,y,ax,ay⟩|⟨ex,x,ax⟩|⟨bounded,x,y,ax⟩
  · obtain ⟨tag,left,right⟩ := compiled.atom inside mem (.inl rfl)
    exact .inl ⟨tag,left.symm ▸ moveSlot _ x,right.symm ▸ moveSlot _ y⟩
  · obtain ⟨tag,left,right⟩ := compiled.atom inside eq (.inr rfl)
    exact .inr (.inl ⟨tag,left.symm ▸ moveSlot _ x,right.symm ▸ moveSlot _ y⟩)
  · exact .inr (.inr (.inl (compiled.other inside bot (.inl rfl)).1))
  · obtain ⟨tag,left,right⟩ := compiled.other inside imp (.inr (.inl rfl))
    refine .inr (.inr (.inr (.inl ⟨tag,left.symm ▸ x,right.symm ▸ y,?_,?_⟩)))
    · rw [left,stages _ x,ax,arity]
    · rw [right,stages _ y,ay,arity]
  · obtain ⟨tag,left,_⟩ := compiled.other inside ex (.inr (.inr rfl))
    refine .inr (.inr (.inr (.inr (.inl ⟨tag,left.symm ▸ x,?_⟩))))
    rw [left,stages _ x,ax,arity]
  · obtain ⟨tag,left,right⟩ := compiled.bounded inside bounded
    refine .inr (.inr (.inr (.inr (.inr ⟨tag,left.symm ▸ x,right.symm ▸ moveSlot _ y,?_⟩))))
    rw [left,stages _ x,ax,arity]

end OpenTuring.SetTheory.Classes.WordInsert
