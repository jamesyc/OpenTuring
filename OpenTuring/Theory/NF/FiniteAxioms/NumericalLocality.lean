module
public import OpenTuring.Theory.NF.FiniteAxioms.NumericalSyntax

/-! Locality of the finite-clause numerical interpretation. The polynomial
interpretation of terms does not depend on the truth predicate. Consequently
a quantifier-free formula only reads the numerical atoms in its own support.
These results apply in any arithmetic structure; neither a standardness nor
a satisfaction assumption is needed. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Numerical
open FFL FFL.FirstOrder
open scoped FFL.FirstOrder.Arithmetic

variable {A : Type u} [ORingStructure A]

theorem relation_value (truth : A → Prop) {ξ : Type v} {n k : Nat}
    (symbol : RelationSymbol k) (arguments : Fin k → Semiterm language ξ n)
    (bound : Fin n → A) (free : ξ → A) :
    (.rel symbol arguments : Semiformula language ξ n).Eval
        (s := structureOf (signature truth)) bound free ↔
      truth ((atomTerm symbol arguments).val bound free) := by
  rw [atomTerm_value truth]
  cases symbol <;> rfl

/-- Changing a truth predicate away from the actual numerical atoms of an
open matrix does not change the value of that matrix. -/
theorem eval_congr_on_atoms {ξ : Type v} {n : Nat}
    (formula : Semiformula language ξ n) (qf : quantifierFree formula = true)
    (first second : A → Prop) (bound : Fin n → A) (free : ξ → A)
    (agreement : ∀ atom ∈ atoms formula,
      first (atom.val bound free) ↔ second (atom.val bound free)) :
    formula.Eval (s := structureOf (signature first)) bound free ↔
      formula.Eval (s := structureOf (signature second)) bound free := by
  induction formula using Semiformula.rec' with
  | hrel symbol arguments =>
    exact (relation_value first symbol arguments bound free).trans
      ((agreement _ (by simp [atoms])).trans
        (relation_value second symbol arguments bound free).symm)
  | hnrel symbol arguments =>
    change (¬(.rel symbol arguments : Semiformula language ξ _).Eval
      (s := structureOf (signature first)) bound free) ↔
      ¬(.rel symbol arguments : Semiformula language ξ _).Eval
        (s := structureOf (signature second)) bound free
    exact not_congr ((relation_value first symbol arguments bound free).trans
      ((agreement _ (by simp [atoms])).trans
        (relation_value second symbol arguments bound free).symm))
  | hverum => rfl
  | hfalsum => rfl
  | hand left right ih jh =>
    have valid : quantifierFree left = true ∧ quantifierFree right = true := by
      simpa [quantifierFree] using qf
    exact and_congr
      (ih valid.1 bound (fun atom member => agreement atom (List.mem_append_left _ member)))
      (jh valid.2 bound (fun atom member => agreement atom (List.mem_append_right _ member)))
  | hor left right ih jh =>
    have valid : quantifierFree left = true ∧ quantifierFree right = true := by
      simpa [quantifierFree] using qf
    exact or_congr
      (ih valid.1 bound (fun atom member => agreement atom (List.mem_append_left _ member)))
      (jh valid.2 bound (fun atom member => agreement atom (List.mem_append_right _ member)))
  | hall body ih => cases qf
  | hexs body ih => cases qf

theorem clause_eval_congr (clause : Clause) (first second : A → Prop)
    (numbers : Fin 4 → A)
    (agreement : ∀ atom ∈ support clause,
      first (atom.val numbers Empty.elim) ↔ second (atom.val numbers Empty.elim)) :
    (Syntax.body clause).Evalb (s := structureOf (signature first)) numbers ↔
      (Syntax.body clause).Evalb (s := structureOf (signature second)) numbers :=
  eval_congr_on_atoms (Syntax.body clause) (clause_quantifierFree clause)
    first second numbers Empty.elim
    (fun atom member => agreement atom (matrix_atoms_in_support clause member))

/-- Every displayed clause has at least one atom, independently of the
additional metadata used to bound the third Cantorian clause. -/
theorem support_nonempty (clause : Clause) : support clause ≠ [] := by
  cases clause with
  | inl clause => cases clause <;> decide
  | inr clause => cases clause <;> decide

theorem support_atom (clause : Clause) : ∃ atom, atom ∈ support clause := by
  cases same : support clause with
  | nil => exact False.elim (support_nonempty clause same)
  | cons atom rest => exact ⟨atom, by simp⟩

end OpenTuring.Theory.NF.FiniteAxioms.Numerical
