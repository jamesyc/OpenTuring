module
public import OpenTuring.SetTheory.Coding.FormulaWordConstructors
public import OpenTuring.SetTheory.Coding.FormulaArguments

/-! Encode ordinary first-order formulas as words in Foundation models of Zermelo set theory. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

namespace OpenTuring.SetTheory.Coding.FormulaWords

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- A semantic relation between an internal code and an external predicate on stage points. -/
structure EncodedPredicate {n : Nat} (P : ∀ d : V, (Fin n → StagePoint d) → Prop)
    (before word index : V) : Prop where
  formed : IsFormulaWord word
  earlierWord : FormulaPrefix before word
  indexMem : index ∈ lh word
  arity : nodeArity word index = (n : V)
  evaluates : ∀ {d args : V} {v : Fin n → StagePoint d}, MatchesArguments args v →
    (Satisfies d word index args ↔ P d v)

private theorem encode_mem {n : Nat} (x y : Fin n) (before : V) (old : IsFormulaWord before) :
    ∃ word index, EncodedPredicate (fun (d : V) (v : Fin n → StagePoint d) => (v x).val ∈ (v y).val) before word index := by
  let record := nodeRecord (n : V) 0 (x.rev.val : V) (y.rev.val : V)
  obtain ⟨entry, semantics⟩ := FormulaNodeAt.append_mem old (ofNat_mem_ω n)
    (ofNat_mem_of_lt x.rev.isLt) (ofNat_mem_of_lt y.rev.isLt)
  refine ⟨before ⁀' record, lh before, entry.formed, FormulaPrefix.append _ _ old.1,
    entry.indexMem, entry.arityEq, ?_⟩
  intro d args values assignment
  rw [semantics assignment.tuple, assignment.reads x, assignment.reads y]

private theorem encode_eq {n : Nat} (x y : Fin n) (before : V) (old : IsFormulaWord before) :
    ∃ word index, EncodedPredicate (fun (d : V) (v : Fin n → StagePoint d) => v x = v y) before word index := by
  let record := nodeRecord (n : V) 1 (x.rev.val : V) (y.rev.val : V)
  let word := before ⁀' record
  have fields := nodeRecord_fields (read_appended_node before record old.1)
  have formed : IsFormulaNode word (lh before) := by
    unfold IsFormulaNode
    rw [fields.1, fields.2.1, fields.2.2.1, fields.2.2.2]
    exact ⟨ofNat_mem_ω _, .inr (.inl ⟨rfl, ofNat_mem_of_lt x.rev.isLt, ofNat_mem_of_lt y.rev.isLt⟩)⟩
  have good := old.append formed
  have hit := appended_index (record := record) old.1
  refine ⟨word, lh before, good, FormulaPrefix.append _ _ old.1, hit, fields.1, ?_⟩
  intro d args values assignment
  apply Satisfies.leaf good hit (fields.1.symm ▸ assignment.tuple)
  intro table
  rw [NodeSatisfies.atomic_eq fields.2.1, fields.2.2.1, fields.2.2.2, assignment.reads x, assignment.reads y]
  exact Subtype.ext_iff.symm

private theorem encode_false (n : Nat) (before : V) (old : IsFormulaWord before) :
    ∃ word index, EncodedPredicate (fun (_ : V) (_ : Fin n → StagePoint _) => False) before word index := by
  let record := nodeRecord (n : V) 2 0 0
  let word := before ⁀' record
  have fields := nodeRecord_fields (read_appended_node before record old.1)
  have formed : IsFormulaNode word (lh before) := by
    unfold IsFormulaNode
    rw [fields.1, fields.2.1]
    exact ⟨ofNat_mem_ω _, .inr (.inr (.inl rfl))⟩
  have good := old.append formed
  have hit := appended_index (record := record) old.1
  refine ⟨word, lh before, good, FormulaPrefix.append _ _ old.1, hit, fields.1, ?_⟩
  intro d args values assignment
  exact Satisfies.leaf good hit (fields.1.symm ▸ assignment.tuple)
    (fun _ => NodeSatisfies.falsity fields.2.1)

private def CanEncode {n : Nat} (P : ∀ d : V, (Fin n → StagePoint d) → Prop) : Prop :=
  ∀ before : V, IsFormulaWord before → ∃ word index, EncodedPredicate P before word index

private theorem CanEncode.of_iff {n : Nat} {P Q : ∀ d : V, (Fin n → StagePoint d) → Prop}
    (encode : CanEncode P) (same : ∀ d v, P d v ↔ Q d v) : CanEncode Q := by
  intro before old
  obtain ⟨word, index, code⟩ := encode before old
  exact ⟨word, index, code.formed, code.earlierWord, code.indexMem, code.arity,
    fun assignment => (code.evaluates assignment).trans (same _ _)⟩

private theorem CanEncode.imp {n : Nat} {P Q : ∀ d : V, (Fin n → StagePoint d) → Prop}
    (encodeA : CanEncode P) (encodeB : CanEncode Q) : CanEncode (fun d v => P d v → Q d v) := by
  intro before old
  obtain ⟨aWord, ai, ac⟩ := encodeA before old
  obtain ⟨bWord, bi, bc⟩ := encodeB aWord ac.formed
  let record := nodeRecord (n : V) 3 ai bi
  have left : FormulaNodeAt bWord ai (n : V) :=
    ⟨bc.formed, bc.earlierWord.length ai ac.indexMem,
      (bc.earlierWord.fields ac.indexMem).1.trans ac.arity⟩
  obtain ⟨entry, semantics⟩ :=
    FormulaNodeAt.append_imp left ⟨bc.formed, bc.indexMem, bc.arity⟩
  have keeps := FormulaPrefix.append bWord record bc.formed.1
  refine ⟨bWord ⁀' record, lh bWord, entry.formed,
    ac.earlierWord.trans (bc.earlierWord.trans keeps), entry.indexMem, entry.arityEq, ?_⟩
  intro d args values assignment
  have leftSat := (bc.earlierWord.satisfaction ac.formed bc.formed ac.indexMem).symm.trans
    (ac.evaluates assignment)
  exact (semantics assignment.tuple).trans (leftSat.imp (bc.evaluates assignment))

private theorem CanEncode.not {n : Nat} {P : ∀ d : V, (Fin n → StagePoint d) → Prop}
    (encode : CanEncode P) : CanEncode (fun d v => ¬P d v) :=
  encode.imp (encode_false n)

private theorem CanEncode.ex {n : Nat} {P : ∀ d : V, (Fin (n + 1) → StagePoint d) → Prop}
    (encode : CanEncode P) : CanEncode (fun d v => ∃ x, P d (Fin.cases x v)) := by
  intro before old
  obtain ⟨inner, oldIndex, prior⟩ := encode before old
  let record := nodeRecord (n : V) 4 oldIndex 0
  obtain ⟨entry, semantics⟩ := FormulaNodeAt.append_ex (ofNat_mem_ω n)
    ⟨prior.formed, prior.indexMem, prior.arity.trans (num_succ_def n)⟩
  have keeps := FormulaPrefix.append inner record prior.formed.1
  refine ⟨inner ⁀' record, lh inner, entry.formed, prior.earlierWord.trans keeps,
    entry.indexMem, entry.arityEq, ?_⟩
  intro d args values assignment
  rw [semantics assignment.tuple]
  have answer (u : StagePoint d) :
      Satisfies d inner oldIndex (args ⁀' u.val) ↔ P d (Fin.cases u values) :=
    prior.evaluates (assignment.append u)
  exact ⟨fun ⟨x, hx, sat⟩ => ⟨⟨x, hx⟩, (answer ⟨x, hx⟩).mp sat⟩,
    fun ⟨x, sat⟩ => ⟨x.val, x.property, (answer x).mpr sat⟩⟩

private def termIndex {n : Nat} : SetTheorySemiterm Empty n → Fin n
  | .bvar i => i
  | .fvar i => nomatch i
  | .func f _ => nomatch f

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
private theorem termIndex_eval {n : Nat} {d : V} (v : Fin n → StagePoint d)
    (t : SetTheorySemiterm Empty n) : t.val v Empty.elim = v (termIndex t) := by
  cases t with
  | bvar i => rfl
  | fvar i => exact nomatch i
  | func f _ => exact nomatch f

/-- Every ordinary Foundation formula has an internal formula word with the same truth value. -/
theorem encode_foundation_formula {n : Nat} (p : SetTheorySemisentence n) (before : V) (old : IsFormulaWord before) :
    ∃ word index, EncodedPredicate (fun d (v : Fin n → StagePoint d) => p.Evalb v) before word index := by
  suffices CanEncode (fun d (v : Fin n → StagePoint d) => p.Evalb v) from this before old
  clear old before
  classical
  induction p using Semiformula.rec' with
  | hverum =>
    exact (CanEncode.not (encode_false (V := V) _)).of_iff fun _ _ => by simp
  | hfalsum => exact encode_false _
  | hrel r terms =>
    cases r
    · exact CanEncode.of_iff (encode_eq (V := V) (termIndex (terms 0)) (termIndex (terms 1)))
        fun _ v => by
          rw [Semiformula.Evalb.eq_1, Semiformula.eval_rel]
          change _ ↔ (terms 0).val v Empty.elim = (terms 1).val v Empty.elim
          rw [termIndex_eval, termIndex_eval]
    · exact CanEncode.of_iff (encode_mem (V := V) (termIndex (terms 0)) (termIndex (terms 1)))
        fun _ v => by
          rw [Semiformula.Evalb.eq_1, Semiformula.eval_rel]
          change _ ↔ ((terms 0).val v Empty.elim).val ∈ ((terms 1).val v Empty.elim).val
          rw [termIndex_eval, termIndex_eval]
  | hnrel r terms =>
    cases r
    · exact (CanEncode.not (encode_eq (V := V) (termIndex (terms 0)) (termIndex (terms 1)))).of_iff
        fun _ v => by
          rw [Semiformula.Evalb.eq_1, Semiformula.eval_nrel]
          change _ ↔ (terms 0).val v Empty.elim ≠ (terms 1).val v Empty.elim
          rw [termIndex_eval, termIndex_eval]
    · exact (CanEncode.not (encode_mem (V := V) (termIndex (terms 0)) (termIndex (terms 1)))).of_iff
        fun _ v => by
          rw [Semiformula.Evalb.eq_1, Semiformula.eval_nrel]
          change _ ↔ ((terms 0).val v Empty.elim).val ∉ ((terms 1).val v Empty.elim).val
          rw [termIndex_eval, termIndex_eval]
  | hand p q hp hq =>
    exact (hp.imp hq.not).not.of_iff fun _ _ => by simp
  | hor p q hp hq =>
    exact (hp.not.imp hq).of_iff fun _ _ => by simp; tauto
  | hall p ih =>
    exact ih.not.ex.not.of_iff fun d v => by
      simp only [Semiformula.Evalb.eq_1, Semiformula.eval_all, not_exists, not_not]
      rfl
  | hexs p ih =>
    exact ih.ex.of_iff fun d v => by
      simp only [Semiformula.Evalb.eq_1, Semiformula.eval_ex]
      rfl

end OpenTuring.SetTheory.Coding.FormulaWords
