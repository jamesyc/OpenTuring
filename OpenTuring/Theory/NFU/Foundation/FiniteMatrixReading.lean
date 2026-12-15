module
public import OpenTuring.Theory.NFU.Foundation.FiniteClauseFacts
public import OpenTuring.Theory.NFU.Foundation.PolynomialMembership

/-! Internal Boolean-matrix transport. The left reader is exactly the
numeric atom replacement used by the Herbrand translation; the right
reader is the quotation of the fixed source checker matrix. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.FiniteMatrixReading
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open OpenTuring.Arithmetic.Interpretation
open NumeralPrinter NumeralPrinter.Polynomial PartitionNumerals
open _root_.FFL.FirstOrder.Entailment
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Unchecked: quantifier subtrees are replaced by falsum. Use `numericMatrix?`
for arbitrary input; correctness requires an open source formula. -/
noncomputable def numericMatrix (marker truth : Bootstrapping.Term V language) {n : Nat} :
    Semisentence NF.FiniteAxioms.language n → (Fin n → V) → Bootstrapping.Formula V language
  | .rel symbol terms, numbers =>
    LocalValuation.readFormula marker truth ((NF.FiniteAxioms.Numerical.atomTerm symbol terms).val numbers Empty.elim)
  | .nrel symbol terms, numbers =>
    ∼LocalValuation.readFormula marker truth ((NF.FiniteAxioms.Numerical.atomTerm symbol terms).val numbers Empty.elim)
  | ⊤, _ => ⊤
  | ⊥, _ => ⊥
  | first ⋏ second, numbers => numericMatrix marker truth first numbers ⋏ numericMatrix marker truth second numbers
  | first ⋎ second, numbers => numericMatrix marker truth first numbers ⋎ numericMatrix marker truth second numbers
  | ∀¹ _, _ | ∃¹ _, _ => ⊥

noncomputable abbrev numericMatrix? (marker truth : Bootstrapping.Term V language) {n : Nat}
    (p : Semisentence NF.FiniteAxioms.language n) (numbers : Fin n → V) :=
  NF.FiniteAxioms.Numerical.readOpen? (fun q => numericMatrix marker truth q numbers) p

@[simp] theorem numericMatrix_and (marker truth : Bootstrapping.Term V language) {n : Nat}
    (first second : Semisentence NF.FiniteAxioms.language n) (numbers : Fin n → V) :
    numericMatrix marker truth (first ⋏ second) numbers =
      numericMatrix marker truth first numbers ⋏ numericMatrix marker truth second numbers := by
  rw [numericMatrix.eq_def]

@[simp] theorem numericMatrix_or (marker truth : Bootstrapping.Term V language) {n : Nat}
    (first second : Semisentence NF.FiniteAxioms.language n) (numbers : Fin n → V) :
    numericMatrix marker truth (first ⋎ second) numbers =
      numericMatrix marker truth first numbers ⋎ numericMatrix marker truth second numbers := by
  rw [numericMatrix.eq_def]

@[simp] theorem readFormula_shift (marker truth : Bootstrapping.Term V language) (number : V) :
    (LocalValuation.readFormula marker truth number).shift =
      LocalValuation.readFormula marker.shift truth.shift number := by
  simp [readFormula_eq,valueFormula,fixedMemberFormula,Bootstrapping.Semiformula.shift_substs]

@[simp] theorem numericMatrix_shift (marker truth : Bootstrapping.Term V language) {n : Nat}
    (formula : Semisentence NF.FiniteAxioms.language n) (numbers : Fin n → V) :
    (numericMatrix marker truth formula numbers).shift =
      numericMatrix marker.shift truth.shift formula numbers := by
  induction formula using FFL.FirstOrder.Semiformula.rec' with
  | hrel _ _ => simp [numericMatrix]
  | hnrel _ _ => simp [numericMatrix]
  | hverum => simp [numericMatrix]
  | hfalsum => simp [numericMatrix]
  | hand first second ih jh => simp [numericMatrix,ih,jh]
  | hor first second ih jh => simp [numericMatrix,ih,jh]
  | hall _ _ => simp [numericMatrix]
  | hexs _ _ => simp [numericMatrix]

theorem numericMatrix_val (marker truth : Bootstrapping.Term V language) {n : Nat}
    (formula : Semisentence NF.FiniteAxioms.language n) (numbers : Fin n → V) :
    (numericMatrix marker truth formula numbers).val =
      NF.FiniteAxioms.LocalReading.matrix (Target := language)
        (LocalValuation.readCode marker.val truth.val) formula numbers := by
  induction formula using FFL.FirstOrder.Semiformula.rec' with
  | hrel _ _ => rfl
  | hnrel _ _ => rfl
  | hverum => rfl
  | hfalsum => rfl
  | hand first second ih jh => simp [numericMatrix,NF.FiniteAxioms.LocalReading.matrix,ih,jh]
  | hor first second ih jh => simp [numericMatrix,NF.FiniteAxioms.LocalReading.matrix,ih,jh]
  | hall _ _ => rfl
  | hexs _ _ => rfl

/-- Quotes the unchecked `FiniteClauseFacts.matrix`, including its falsum
fallback for quantifiers. Use `sourceMatrix?` for arbitrary input. -/
noncomputable def sourceMatrix (formula : Semisentence NF.FiniteAxioms.language 4)
    (marker : Bootstrapping.Term V language) (arguments : Fin 4 → Bootstrapping.Term V language)
    (truth cutoff : Bootstrapping.Term V language) : Bootstrapping.Formula V language :=
  (⌜FiniteClauseFacts.matrix formula⌝ : Bootstrapping.Semiformula V language 7).subst
    ![marker,arguments 0,arguments 1,arguments 2,arguments 3,truth,cutoff]

noncomputable abbrev sourceMatrix? (p : Semisentence NF.FiniteAxioms.language 4)
    (marker : Bootstrapping.Term V language) (arguments : Fin 4 → Bootstrapping.Term V language)
    (truth cutoff : Bootstrapping.Term V language) :=
  NF.FiniteAxioms.Numerical.readOpen? (fun q => sourceMatrix q marker arguments truth cutoff) p

theorem sourceMatrix_rel {k : Nat} (symbol : NF.FiniteAxioms.RelationSymbol k)
    (terms : Fin k → ClosedSemiterm NF.FiniteAxioms.language 4)
    (marker : Bootstrapping.Term V language) (arguments : Fin 4 → Bootstrapping.Term V language)
    (truth cutoff : Bootstrapping.Term V language) :
    sourceMatrix (.rel symbol terms) marker arguments truth cutoff =
      polynomialMemberFormula (NF.FiniteAxioms.Numerical.atomTerm symbol terms) marker arguments truth := by
  simp [sourceMatrix,FiniteClauseFacts.matrix,FiniteClauseFacts.trueAtom,polynomialMemberFormula,
    Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail]

theorem sourceMatrix_nrel {k : Nat} (symbol : NF.FiniteAxioms.RelationSymbol k)
    (terms : Fin k → ClosedSemiterm NF.FiniteAxioms.language 4)
    (marker : Bootstrapping.Term V language) (arguments : Fin 4 → Bootstrapping.Term V language)
    (truth cutoff : Bootstrapping.Term V language) :
    sourceMatrix (.nrel symbol terms) marker arguments truth cutoff =
      ∼polynomialMemberFormula (NF.FiniteAxioms.Numerical.atomTerm symbol terms) marker arguments truth := by
  simp [sourceMatrix,FiniteClauseFacts.matrix,FiniteClauseFacts.trueAtom,polynomialMemberFormula,
    Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail]

@[simp] theorem sourceMatrix_top (marker : Bootstrapping.Term V language)
    (arguments : Fin 4 → Bootstrapping.Term V language) (truth cutoff : Bootstrapping.Term V language) :
    sourceMatrix ⊤ marker arguments truth cutoff = ⊤ := by
  simp [sourceMatrix]

@[simp] theorem sourceMatrix_bot (marker : Bootstrapping.Term V language)
    (arguments : Fin 4 → Bootstrapping.Term V language) (truth cutoff : Bootstrapping.Term V language) :
    sourceMatrix ⊥ marker arguments truth cutoff = ⊥ := by
  simp [sourceMatrix]

@[simp] theorem sourceMatrix_and (first second : Semisentence NF.FiniteAxioms.language 4)
    (marker : Bootstrapping.Term V language) (arguments : Fin 4 → Bootstrapping.Term V language)
    (truth cutoff : Bootstrapping.Term V language) :
    sourceMatrix (first ⋏ second) marker arguments truth cutoff =
      sourceMatrix first marker arguments truth cutoff ⋏ sourceMatrix second marker arguments truth cutoff := by
  simp [sourceMatrix]

@[simp] theorem sourceMatrix_or (first second : Semisentence NF.FiniteAxioms.language 4)
    (marker : Bootstrapping.Term V language) (arguments : Fin 4 → Bootstrapping.Term V language)
    (truth cutoff : Bootstrapping.Term V language) :
    sourceMatrix (first ⋎ second) marker arguments truth cutoff =
      sourceMatrix first marker arguments truth cutoff ⋎ sourceMatrix second marker arguments truth cutoff := by
  simp [sourceMatrix]

theorem prop_iff_neg {U : InternalTheory V language} {C A B : Bootstrapping.Formula V language}
    (equivalence : U ⊢ C 🡒 (A 🡘 B)) : U ⊢ C 🡒 (∼A 🡘 ∼B) := by
  classical
  exact Entailment.FiniteContext.deduct' (Entailment.ENN_of_E
    (Entailment.FiniteContext.deductInv' equivalence))

theorem prop_iff_and {U : InternalTheory V language} {C A B D E : Bootstrapping.Formula V language}
    (first : U ⊢ C 🡒 (A 🡘 B)) (second : U ⊢ C 🡒 (D 🡘 E)) :
    U ⊢ C 🡒 ((A ⋏ D) 🡘 (B ⋏ E)) := by
  classical
  exact Entailment.FiniteContext.deduct' (Entailment.EKK_of_E_of_E
    (Entailment.FiniteContext.deductInv' first) (Entailment.FiniteContext.deductInv' second))

theorem prop_iff_or {U : InternalTheory V language} {C A B D E : Bootstrapping.Formula V language}
    (first : U ⊢ C 🡒 (A 🡘 B)) (second : U ⊢ C 🡒 (D 🡘 E)) :
    U ⊢ C 🡒 ((A ⋎ D) 🡘 (B ⋎ E)) := by
  classical
  exact Entailment.FiniteContext.deduct' (Entailment.EAA_of_E_of_E
    (Entailment.FiniteContext.deductInv' first) (Entailment.FiniteContext.deductInv' second))

variable {T : Theory language} [T.Δ₁]
variable (stock : ∀ sentence ∈ calculationSentences, T ⊢ sentence)
include stock

theorem matrix_reading (formula : Semisentence NF.FiniteAxioms.language 4) (shape : formula.Open)
    (coherence : ∀ term ∈ NF.FiniteAxioms.Numerical.atoms formula, T ⊢ polynomialCoherenceSentence term)
    (numbers : Fin 4 → V) (condition : Bootstrapping.Formula V language)
    (marker : Bootstrapping.Term V language) (arguments : Fin 4 → Bootstrapping.Term V language)
    (inputs : ∀ i, T.internalize V ⊢ condition 🡒 numeralAt fixedNumeralInterpretation marker (numbers i) (arguments i))
    (truth cutoff : Bootstrapping.Term V language) :
    T.internalize V ⊢ condition 🡒
      (numericMatrix marker truth formula numbers 🡘 sourceMatrix formula marker arguments truth cutoff) := by
  revert coherence
  apply OpenTuring.FirstOrder.openFormula_induction (formula := formula) (openFormula := shape)
  · intro _
    simp only [numericMatrix,sourceMatrix_top]
    cl_prover
  · intro _
    simp only [numericMatrix,sourceMatrix_bot]
    cl_prover
  · intro k symbol terms coherence
    rw [numericMatrix,sourceMatrix_rel]
    exact polynomial_membership stock _ (coherence _ (by simp [NF.FiniteAxioms.Numerical.atoms]))
      numbers condition marker arguments inputs truth
  · intro k symbol terms coherence
    rw [numericMatrix,sourceMatrix_nrel]
    apply prop_iff_neg
    exact polynomial_membership stock _ (coherence _ (by simp [NF.FiniteAxioms.Numerical.atoms]))
      numbers condition marker arguments inputs truth
  · intro first second _ _ ih jh coherence
    rw [numericMatrix_and,sourceMatrix_and]
    apply prop_iff_and
    · exact ih (fun term member => coherence term (List.mem_append_left _ member))
    · exact jh (fun term member => coherence term (List.mem_append_right _ member))
  · intro first second _ _ ih jh coherence
    rw [numericMatrix_or,sourceMatrix_or]
    apply prop_iff_or
    · exact ih (fun term member => coherence term (List.mem_append_left _ member))
    · exact jh (fun term member => coherence term (List.mem_append_right _ member))

end OpenTuring.Theory.NFU.Foundation.FiniteMatrixReading
