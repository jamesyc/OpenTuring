module
public import OpenTuring.Theory.NFU.Foundation.ClauseDischarge

/-! Clause proofs with the four represented input witnesses discharged.
Only the cutoff numeral and the actual satisfaction witness remain as
source assumptions. Numeric arguments are arbitrary internal values. -/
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

noncomputable def fourInputFormula (marker : Bootstrapping.Term V language)
    (numbers : Fin 4 → V) (arguments : Fin 4 → Bootstrapping.Term V language) :
    Bootstrapping.Formula V language :=
  numeralAt fixedNumeralInterpretation marker (numbers 0) (arguments 0) ⋏
    (numeralAt fixedNumeralInterpretation marker (numbers 1) (arguments 1) ⋏
      (numeralAt fixedNumeralInterpretation marker (numbers 2) (arguments 2) ⋏
        numeralAt fixedNumeralInterpretation marker (numbers 3) (arguments 3)))

theorem fourInput_proof {U : InternalTheory V language} (marker : Bootstrapping.Term V language)
    (numbers : Fin 4 → V) (arguments : Fin 4 → Bootstrapping.Term V language) (i : Fin 4) :
    U ⊢ fourInputFormula marker numbers arguments 🡒
      numeralAt fixedNumeralInterpretation marker (numbers i) (arguments i) := by
  unfold fourInputFormula
  refine Fin.cases ?_ (fun i => ?_) i
  · cl_prover
  · refine Fin.cases ?_ (fun i => ?_) i
    · cl_prover
    · refine Fin.cases ?_ (fun i => ?_) i
      · cl_prover
      · rw [Fin.fin_one_eq_zero i]
        cl_prover

theorem prop_four_to_chain {U : InternalTheory V language} {A B C D R : Bootstrapping.Formula V language}
    (proof : U ⊢ (A ⋏ (B ⋏ (C ⋏ D))) 🡒 R) : U ⊢ A 🡒 B 🡒 C 🡒 D 🡒 R := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  apply Entailment.FiniteContext.deduct
  apply Entailment.FiniteContext.deduct
  have a : [D,C,B,A] ⊢[U] A := Entailment.FiniteContext.by_axm (by simp)
  have b : [D,C,B,A] ⊢[U] B := Entailment.FiniteContext.by_axm (by simp)
  have c : [D,C,B,A] ⊢[U] C := Entailment.FiniteContext.by_axm₁
  have d : [D,C,B,A] ⊢[U] D := Entailment.FiniteContext.by_axm₀
  exact Entailment.FiniteContext.of' proof ⨀
    Entailment.K_intro a (Entailment.K_intro b (Entailment.K_intro c d))

variable {T : Theory language} [T.Δ₁]
variable (stock : ∀ sentence ∈ FiniteReadingStock.sentences, T ⊢ sentence)
include stock
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := language)

theorem read_clause (clause : NF.FiniteAxioms.Clause) (numbers : Fin 4 → V)
    (marker truth cutoff : Bootstrapping.Term V language) {bound : V}
    (bounds : ∀ term ∈ NF.FiniteAxioms.Numerical.support clause, term.val numbers Empty.elim < bound) :
    T.internalize V ⊢ numeralAt fixedNumeralInterpretation marker bound cutoff 🡒
      fixedFormula truth 🡒 satFormula truth cutoff 🡒
        numericMatrix marker truth (NF.FiniteAxioms.Syntax.body clause) numbers := by
  refine ?_ ⨀ numeral_exists (FiniteReadingStock.calculation_stock stock) marker (numbers 0) ⨀
    numeral_exists (FiniteReadingStock.calculation_stock stock) marker (numbers 1) ⨀
    numeral_exists (FiniteReadingStock.calculation_stock stock) marker (numbers 2) ⨀
    numeral_exists (FiniteReadingStock.calculation_stock stock) marker (numbers 3)
  unfold valueFormula
  apply exs_imp!
  nrm
  apply exs_imp_ctx!
  nrm
  apply exs_imp_ctx₂!
  nrm
  apply exs_imp_ctx₃!
  nrm
  let arguments : Fin 4 → Bootstrapping.Term V language := ![&'3,&'2,&'1,&'0]
  have proof := read_clause_with_inputs stock clause numbers
    (fourInputFormula marker.shift.shift.shift.shift numbers arguments)
    marker.shift.shift.shift.shift arguments
    (fourInput_proof marker.shift.shift.shift.shift numbers arguments)
    truth.shift.shift.shift.shift cutoff.shift.shift.shift.shift bounds
  unfold fourInputFormula at proof
  exact prop_four_to_chain proof

end OpenTuring.Theory.NFU.Foundation.ClauseDischarge
