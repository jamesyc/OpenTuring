module
public import OpenTuring.Theory.NFU.Foundation.FiniteReadingStock
public import OpenTuring.FirstOrder.InternalExistentialInputs

/-! Discharging actual numeric clause instances from one bounded source
satisfaction witness. The bound is checked in the ambient arithmetic
model; all clause, graph, and numeral proofs are genuine internal proofs. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.ClauseDischarge
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open OpenTuring.Arithmetic.Interpretation
open NumeralPrinter NumeralPrinter.Polynomial PartitionNumerals FiniteMatrixReading
open OpenTuring.FirstOrder.InternalQuantifiers
open _root_.FFL.FirstOrder.Entailment
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open scoped OpenTuring.Arithmetic.Interpretation.ProofTactics
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def fixedFormula (truth : Bootstrapping.Term V language) : Bootstrapping.Formula V language :=
  (⌜GraphSyntax.graphFixedDef⌝ : Bootstrapping.Semiformula V language 1).subst ![truth]

noncomputable def satFormula (truth cutoff : Bootstrapping.Term V language) : Bootstrapping.Formula V language :=
  (⌜FiniteSatisfaction.satDef⌝ : Bootstrapping.Semiformula V language 2).subst ![truth,cutoff]

@[simp] theorem fixedFormula_shift (truth : Bootstrapping.Term V language) :
    (fixedFormula truth).shift = fixedFormula truth.shift := by
  simp [fixedFormula,Bootstrapping.Semiformula.shift_substs]

@[simp] theorem satFormula_shift (truth cutoff : Bootstrapping.Term V language) :
    (satFormula truth cutoff).shift = satFormula truth.shift cutoff.shift := by
  simp [satFormula,Bootstrapping.Semiformula.shift_substs]

noncomputable def sourceSupport (terms : List (ArithmeticSemiterm Empty 4))
    (marker : Bootstrapping.Term V language) (arguments : Fin 4 → Bootstrapping.Term V language)
    (truth cutoff : Bootstrapping.Term V language) : Bootstrapping.Formula V language :=
  (⌜FiniteClauseFacts.conjunction (terms.map FiniteClauseFacts.belowAtom)⌝ :
    Bootstrapping.Semiformula V language 7).subst
      ![marker,arguments 0,arguments 1,arguments 2,arguments 3,truth,cutoff]

@[simp] theorem sourceSupport_nil (marker : Bootstrapping.Term V language)
    (arguments : Fin 4 → Bootstrapping.Term V language) (truth cutoff : Bootstrapping.Term V language) :
    sourceSupport [] marker arguments truth cutoff = ⊤ := by
  simp [sourceSupport,FiniteClauseFacts.conjunction]

theorem sourceSupport_cons (term : ArithmeticSemiterm Empty 4) (terms : List (ArithmeticSemiterm Empty 4))
    (marker : Bootstrapping.Term V language) (arguments : Fin 4 → Bootstrapping.Term V language)
    (truth cutoff : Bootstrapping.Term V language) :
    sourceSupport (term::terms) marker arguments truth cutoff =
      polynomialMemberFormula term marker arguments cutoff ⋏ sourceSupport terms marker arguments truth cutoff := by
  simp [sourceSupport,FiniteClauseFacts.conjunction,FiniteClauseFacts.belowAtom,polynomialMemberFormula,
    Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail]

theorem prop_two_conj {U : InternalTheory V language} {C D A B : Bootstrapping.Formula V language}
    (left : U ⊢ C 🡒 D 🡒 A) (right : U ⊢ C 🡒 D 🡒 B) : U ⊢ C 🡒 D 🡒 (A ⋏ B) := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  have c : [D,C] ⊢[U] C := Entailment.FiniteContext.by_axm₁
  have d : [D,C] ⊢[U] D := Entailment.FiniteContext.by_axm₀
  exact Entailment.K_intro (Entailment.FiniteContext.of' left ⨀ c ⨀ d)
    (Entailment.FiniteContext.of' right ⨀ c ⨀ d)

theorem support_proof {U : InternalTheory V language} {C D : Bootstrapping.Formula V language}
    (terms : List (ArithmeticSemiterm Empty 4)) (marker : Bootstrapping.Term V language)
    (arguments : Fin 4 → Bootstrapping.Term V language) (truth cutoff : Bootstrapping.Term V language)
    (each : ∀ term ∈ terms, U ⊢ C 🡒 D 🡒 polynomialMemberFormula term marker arguments cutoff) :
    U ⊢ C 🡒 D 🡒 sourceSupport terms marker arguments truth cutoff := by
  induction terms with
  | nil => simp only [sourceSupport_nil]; cl_prover
  | cons term terms ih =>
    rw [sourceSupport_cons]
    exact prop_two_conj (each term (by simp)) (ih (fun t member => each t (by simp [member])))

theorem prop_clause {U : InternalTheory V language}
    {C N P0 P1 P2 P3 PN F S B M Q : Bootstrapping.Formula V language}
    (first : U ⊢ C 🡒 P0) (second : U ⊢ C 🡒 P1)
    (third : U ⊢ C 🡒 P2) (fourth : U ⊢ C 🡒 P3)
    (cutoff : U ⊢ N 🡒 PN) (bounded : U ⊢ C 🡒 N 🡒 B)
    (law : U ⊢ P0 🡒 P1 🡒 P2 🡒 P3 🡒 PN 🡒 F 🡒 S 🡒 B 🡒 M)
    (reading : U ⊢ C 🡒 (Q 🡘 M)) : U ⊢ C 🡒 N 🡒 F 🡒 S 🡒 Q := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  apply Entailment.FiniteContext.deduct
  apply Entailment.FiniteContext.deduct
  have c : [S,F,N,C] ⊢[U] C := Entailment.FiniteContext.by_axm (by simp)
  have n : [S,F,N,C] ⊢[U] N := Entailment.FiniteContext.by_axm (by simp)
  have f : [S,F,N,C] ⊢[U] F := Entailment.FiniteContext.by_axm₁
  have s : [S,F,N,C] ⊢[U] S := Entailment.FiniteContext.by_axm₀
  have source := Entailment.FiniteContext.of' law ⨀ (Entailment.FiniteContext.of' first ⨀ c) ⨀
    (Entailment.FiniteContext.of' second ⨀ c) ⨀ (Entailment.FiniteContext.of' third ⨀ c) ⨀
    (Entailment.FiniteContext.of' fourth ⨀ c) ⨀ (Entailment.FiniteContext.of' cutoff ⨀ n) ⨀ f ⨀ s ⨀
    (Entailment.FiniteContext.of' bounded ⨀ c ⨀ n)
  exact Entailment.K_right (Entailment.FiniteContext.of' reading ⨀ c) ⨀ source

variable {T : Theory language} [T.Δ₁]
variable (stock : ∀ sentence ∈ FiniteReadingStock.sentences, T ⊢ sentence)
include stock

theorem read_clause_with_inputs (clause : NF.FiniteAxioms.Clause) (numbers : Fin 4 → V)
    (condition : Bootstrapping.Formula V language) (marker : Bootstrapping.Term V language)
    (arguments : Fin 4 → Bootstrapping.Term V language)
    (inputs : ∀ i, T.internalize V ⊢ condition 🡒 numeralAt fixedNumeralInterpretation marker (numbers i) (arguments i))
    (truth cutoff : Bootstrapping.Term V language) {bound : V}
    (bounds : ∀ term ∈ NF.FiniteAxioms.Numerical.support clause, term.val numbers Empty.elim < bound) :
    T.internalize V ⊢ condition 🡒 numeralAt fixedNumeralInterpretation marker bound cutoff 🡒
      fixedFormula truth 🡒 satFormula truth cutoff 🡒 numericMatrix marker truth (NF.FiniteAxioms.Syntax.body clause) numbers := by
  have law₁ := TProof.specialize₄!
    (by
      simpa [FiniteClauseFacts.clauseSentence] using
        (internal_provable_of_outer_provable (V := V) (FiniteReadingStock.clause stock clause)))
    (arguments 2) (arguments 1) (arguments 0) marker
  simp only [Bootstrapping.Semiformula.substs_all] at law₁
  have law := TProof.specialize₃! law₁ cutoff truth (arguments 3)
  simp [Sentence.typed_quote_def,SemitermVec.q,Semiformula.substs_substs,
    Bootstrapping.Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail] at law
  have firsts (i : Fin 4) := TProof.specialize!
    (numeral_predicate (FiniteReadingStock.calculation_stock stock) marker (numbers i)) (arguments i)
  have last := TProof.specialize!
    (numeral_predicate (FiniteReadingStock.calculation_stock stock) marker bound) cutoff
  nrm at firsts last
  have guarded (i : Fin 4) := Entailment.C_trans (inputs i) (firsts i)
  have bounded := support_proof (NF.FiniteAxioms.Numerical.support clause) marker arguments truth cutoff
    (fun term member => polynomial_below (FiniteReadingStock.calculation_stock stock)
      (FiniteReadingStock.order_membership stock) term (FiniteReadingStock.coherence stock clause term member)
      numbers condition marker arguments inputs cutoff (bounds term member))
  have openClause : (NF.FiniteAxioms.Syntax.body clause).Open := by
    cases clause with
    | inl clause => cases clause <;> rfl
    | inr clause => cases clause <;> rfl
  have reading := matrix_reading (FiniteReadingStock.calculation_stock stock) _ openClause
    (fun term member => FiniteReadingStock.coherence stock clause term
      (NF.FiniteAxioms.Numerical.matrix_atoms_in_support clause member)) numbers condition marker arguments inputs truth cutoff
  have sourceLaw : T.internalize V ⊢
      (⌜predicateDef⌝ : Bootstrapping.Semiformula V language 1).subst ![arguments 0] 🡒
      (⌜predicateDef⌝ : Bootstrapping.Semiformula V language 1).subst ![arguments 1] 🡒
      (⌜predicateDef⌝ : Bootstrapping.Semiformula V language 1).subst ![arguments 2] 🡒
      (⌜predicateDef⌝ : Bootstrapping.Semiformula V language 1).subst ![arguments 3] 🡒
      (⌜predicateDef⌝ : Bootstrapping.Semiformula V language 1).subst ![cutoff] 🡒
      fixedFormula truth 🡒 satFormula truth cutoff 🡒
      sourceSupport (NF.FiniteAxioms.Numerical.support clause) marker arguments truth cutoff 🡒
      sourceMatrix (NF.FiniteAxioms.Syntax.body clause) marker arguments truth cutoff := by
    simpa [fixedFormula,satFormula,sourceSupport,sourceMatrix,Sentence.typed_quote_def] using law
  exact prop_clause (guarded 0) (guarded 1) (guarded 2) (guarded 3) last bounded sourceLaw reading

end OpenTuring.Theory.NFU.Foundation.ClauseDischarge
