module
public import OpenTuring.Theory.NFU.Foundation.PolynomialMembership

/-! Internally checked positive support bounds. A strict inequality of
ambient arithmetic values produces a source proof that the represented
polynomial value belongs to the represented cutoff. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.PartitionNumerals
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open OpenTuring.Arithmetic.Interpretation
open NumeralPrinter NumeralPrinter.Polynomial
open OpenTuring.FirstOrder.InternalQuantifiers
open _root_.FFL.FirstOrder.Entailment
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open scoped OpenTuring.Arithmetic.Interpretation.ProofTactics
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {T : Theory language} [T.Δ₁]
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := language)

theorem prop_numeric_member {U : InternalTheory V language}
    {A B PA PB L M : Bootstrapping.Formula V language}
    (first : U ⊢ A 🡒 PA) (second : U ⊢ B 🡒 PB)
    (comparison : U ⊢ A 🡒 B 🡒 L) (law : U ⊢ PA 🡒 PB 🡒 (L 🡘 M)) :
    U ⊢ A 🡒 B 🡒 M := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  have a : [B,A] ⊢[U] A := Entailment.FiniteContext.by_axm₁
  have b : [B,A] ⊢[U] B := Entailment.FiniteContext.by_axm₀
  have pa := Entailment.FiniteContext.of' first ⨀ a
  have pb := Entailment.FiniteContext.of' second ⨀ b
  have iff := Entailment.FiniteContext.of' law ⨀ pa ⨀ pb
  exact Entailment.K_left iff ⨀ (Entailment.FiniteContext.of' comparison ⨀ a ⨀ b)

variable (stock : ∀ sentence ∈ calculationSentences, T ⊢ sentence)
variable (orderMembership : T ⊢ lessThanMembershipSentence)
include stock orderMembership

theorem numeral_membership (marker output cutoff : Bootstrapping.Term V language)
    {n bound : V} (less : n < bound) :
    T.internalize V ⊢ numeralAt fixedNumeralInterpretation marker n output 🡒
      numeralAt fixedNumeralInterpretation marker bound cutoff 🡒
      (⌜GraphSyntax.graphMembershipDef⌝ : Bootstrapping.Semiformula V language 2).subst ![output,cutoff] := by
  have first := TProof.specialize! (numeral_predicate stock marker n) output
  have second := TProof.specialize! (numeral_predicate stock marker bound) cutoff
  have comparison := TProof.specialize₂! (numeral_lessThan stock marker less) cutoff output
  nrm at first second comparison
  have law := TProof.specialize₃!
    (by simpa [lessThanMembershipSentence] using
      internal_provable_of_outer_provable (V := V) orderMembership) cutoff output marker
  simp [Sentence.typed_quote_def,Semiformula.substs_substs,
    Bootstrapping.Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail] at law
  simp only [Sentence.typed_quote_def] at first second comparison ⊢
  exact prop_numeric_member first second comparison law

theorem numeral_read_below (marker cutoff : Bootstrapping.Term V language)
    {n bound : V} (less : n < bound) :
    T.internalize V ⊢ numeralAt fixedNumeralInterpretation marker bound cutoff 🡒
      LocalValuation.readFormula marker cutoff n := by
  rw [readFormula_eq]
  refine ?_ ⨀ numeral_exists stock marker n
  unfold valueFormula
  apply exs_imp!
  nrm
  refine imp_exs_of₂! (&'0) ?_
  simp [fixedMemberFormula,Bootstrapping.Semiformula.shift_substs,
    Bootstrapping.Semiformula.substs_substs]
  have member := numeral_membership stock orderMembership marker.shift (&'0) cutoff.shift less
  cl_prover [member]

theorem polynomial_below (term : ArithmeticSemiterm Empty 4)
    (coherence : T ⊢ polynomialCoherenceSentence term) (numbers : Fin 4 → V)
    (condition : Bootstrapping.Formula V language)
    (marker : Bootstrapping.Term V language) (arguments : Fin 4 → Bootstrapping.Term V language)
    (inputs : ∀ i, T.internalize V ⊢ condition 🡒 numeralAt fixedNumeralInterpretation marker (numbers i) (arguments i))
    (cutoff : Bootstrapping.Term V language) {bound : V}
    (less : term.val numbers Empty.elim < bound) :
    T.internalize V ⊢ condition 🡒 numeralAt fixedNumeralInterpretation marker bound cutoff 🡒
      polynomialMemberFormula term marker arguments cutoff := by
  have equivalence := polynomial_membership stock term coherence numbers condition marker arguments inputs cutoff
  have member := numeral_read_below stock orderMembership marker cutoff less
  cl_prover [equivalence,member]

end OpenTuring.Theory.NFU.Foundation.PartitionNumerals
