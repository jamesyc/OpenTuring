module
public import OpenTuring.ClassicalProof.Arithmetic.Translation

/-! Free-variable bounds for the existing translation from bounded arithmetic
syntax to named arithmetic syntax. These proofs are independent of PA and of
the membership theory in which arithmetic will be interpreted. -/
@[expose] public section
namespace OpenTuring.ClassicalProof.Arithmetic.Translation
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model

theorem termToPA_freshVar {n : Nat} :
    ∀ t : L_arith.Term (Empty ⊕ Fin n), (termToPA t).freshVar ≤ n
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => Nat.succ_le_of_lt i.isLt
  | .func .zero _ => Nat.zero_le _
  | .func .succ ts => termToPA_freshVar (ts 0)
  | .func .add ts => max_le (termToPA_freshVar (ts 0)) (termToPA_freshVar (ts 1))
  | .func .mul ts => max_le (termToPA_freshVar (ts 0)) (termToPA_freshVar (ts 1))

theorem bfToPA_hasFree_false : ∀ {n : Nat}
    (p : L_arith.BoundedFormula Empty n) (i : Nat), n ≤ i →
    (bfToPA p).hasFree i = false
  | _, .falsum, _, _ => rfl
  | _, .equal a b, _, hi => by
    simp only [bfToPA, PAFormula.hasFree,
      hasVar_false_of_freshVar_le ((termToPA_freshVar a).trans hi),
      hasVar_false_of_freshVar_le ((termToPA_freshVar b).trans hi), Bool.or_self]
  | _, .rel r _, _, _ => Empty.elim r
  | _, .imp p q, i, hi => by
    simp only [bfToPA, PAFormula.hasFree,
      bfToPA_hasFree_false p i hi, bfToPA_hasFree_false q i hi, Bool.or_self]
  | n, .all p, i, hi => by
    by_cases same : n = i
    · simp [bfToPA, PAFormula.hasFree, same]
    · have next : n + 1 ≤ i := by omega
      simp [bfToPA, PAFormula.hasFree, bfToPA_hasFree_false p i next]

/-- A closed bounded sentence translates to a genuinely closed named formula. -/
theorem sentenceToPA_closed (p : L_arith.Sentence) (i : Nat) :
    (bfToPA p).hasFree i = false :=
  bfToPA_hasFree_false p i (Nat.zero_le _)

end OpenTuring.ClassicalProof.Arithmetic.Translation
