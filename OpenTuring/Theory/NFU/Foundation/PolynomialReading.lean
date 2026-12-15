module
public import OpenTuring.Theory.NFU.Foundation.PolynomialFacts
public import OpenTuring.Theory.NFU.Foundation.LocalValuation
public import OpenTuring.FirstOrder.InternalGraphMembership

/-! Exact internal proof transport from the uniform numeral reader to
fixed polynomial graph membership. All numbers are elements of the
ambient arithmetic model. The source hypotheses are actual ordinary
proofs of the finite calculation stock and one fixed coherence sentence. -/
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
variable (stock : ∀ sentence ∈ calculationSentences, T ⊢ sentence)
include stock

local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := language)
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := language)

theorem polynomial_graph (term : ArithmeticSemiterm Empty 4) (numbers : Fin 4 → V)
    (condition : Bootstrapping.Formula V language)
    (marker : Bootstrapping.Term V language) (arguments : Fin 4 → Bootstrapping.Term V language)
    (inputs : ∀ i, T.internalize V ⊢ condition 🡒 numeralAt fixedNumeralInterpretation marker (numbers i) (arguments i))
    (output : Bootstrapping.Term V language) :
    T.internalize V ⊢ condition 🡒
      numeralAt fixedNumeralInterpretation marker (term.val numbers Empty.elim) output 🡒
      (⌜closedGraph fixedNumeralInterpretation term⌝ : Bootstrapping.Semiformula V language 6).subst
        (output :> marker :> arguments) := by
  rw [closedGraph_at]
  exact calculate (calculation_predicateFacts stock) (calculation_existenceFacts stock)
    (calculation_functionFacts stock) (calculation_additionFacts stock)
    (calculation_multiplicationFacts stock) term numbers condition marker arguments inputs output

omit stock in
theorem prop_polynomial_coherence {U : InternalTheory V language}
    {C A B D E G H M N : Bootstrapping.Formula V language}
    (first : U ⊢ C 🡒 A) (second : U ⊢ C 🡒 B)
    (third : U ⊢ C 🡒 D) (fourth : U ⊢ C 🡒 E)
    (law : U ⊢ A 🡒 B 🡒 D 🡒 E 🡒 G 🡒 H 🡒 (M 🡘 N)) :
    U ⊢ C 🡒 G 🡒 H 🡒 (M 🡘 N) := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  apply Entailment.FiniteContext.deduct
  have c : [H,G,C] ⊢[U] C := Entailment.FiniteContext.by_axm (by simp)
  have g : [H,G,C] ⊢[U] G := Entailment.FiniteContext.by_axm₁
  have h : [H,G,C] ⊢[U] H := Entailment.FiniteContext.by_axm₀
  exact Entailment.FiniteContext.of' law ⨀ (Entailment.FiniteContext.of' first ⨀ c) ⨀
    (Entailment.FiniteContext.of' second ⨀ c) ⨀ (Entailment.FiniteContext.of' third ⨀ c) ⨀
    (Entailment.FiniteContext.of' fourth ⨀ c) ⨀ g ⨀ h

theorem polynomial_coherence (term : ArithmeticSemiterm Empty 4)
    (coherence : T ⊢ polynomialCoherenceSentence term) (numbers : Fin 4 → V)
    (condition : Bootstrapping.Formula V language)
    (marker : Bootstrapping.Term V language) (arguments : Fin 4 → Bootstrapping.Term V language)
    (inputs : ∀ i, T.internalize V ⊢ condition 🡒 numeralAt fixedNumeralInterpretation marker (numbers i) (arguments i))
    (x y target : Bootstrapping.Term V language) :
    T.internalize V ⊢ condition 🡒
      (⌜closedGraph fixedNumeralInterpretation term⌝ : Bootstrapping.Semiformula V language 6).subst
        (x :> marker :> arguments) 🡒
      (⌜closedGraph fixedNumeralInterpretation term⌝ : Bootstrapping.Semiformula V language 6).subst
        (y :> marker :> arguments) 🡒
      ((⌜GraphSyntax.graphMembershipDef⌝ : Bootstrapping.Semiformula V language 2).subst ![x,target] 🡘
        (⌜GraphSyntax.graphMembershipDef⌝ : Bootstrapping.Semiformula V language 2).subst ![y,target]) := by
  have law₁ := TProof.specialize₄!
    (by simpa [polynomialCoherenceSentence] using internal_provable_of_outer_provable (V := V) coherence)
    (arguments 2) (arguments 1) (arguments 0) marker
  simp only [Bootstrapping.Semiformula.substs_all] at law₁
  have law := TProof.specialize₄! law₁ target y x (arguments 3)
  simp [Sentence.typed_quote_def,
    SemitermVec.q,Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail] at law
  have predicates (i : Fin 4) := TProof.specialize!
    (numeral_predicate stock marker (numbers i)) (arguments i)
  nrm at predicates
  have guarded (i : Fin 4) := Entailment.C_trans (inputs i) (predicates i)
  have args : arguments = ![arguments 0,arguments 1,arguments 2,arguments 3] := by
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    rw [Fin.fin_one_eq_zero i]
    rfl
  simp only [Sentence.typed_quote_def] at guarded ⊢
  rw [args]
  exact prop_polynomial_coherence (guarded 0) (guarded 1) (guarded 2) (guarded 3) law

end OpenTuring.Theory.NFU.Foundation.PartitionNumerals
