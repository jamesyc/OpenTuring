module
public import OpenTuring.Theory.NFU.Foundation.PolynomialReading

/-! The two existential atom readers agree by actual internal proofs:
the numeric reader uses the uniform numeral graph, while the fixed source
checker uses a fixed polynomial graph. -/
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
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := language)
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := language)

noncomputable def polynomialGraphFormula (term : ArithmeticSemiterm Empty 4)
    (marker : Bootstrapping.Term V language) (arguments : Fin 4 → Bootstrapping.Term V language) :
    Bootstrapping.Semiformula V language 1 :=
  (⌜closedGraph fixedNumeralInterpretation term⌝ : Bootstrapping.Semiformula V language 6).subst
    ![#'0,cl marker,cl (arguments 0),cl (arguments 1),cl (arguments 2),cl (arguments 3)]

noncomputable def fixedMemberFormula (target : Bootstrapping.Term V language) :
    Bootstrapping.Semiformula V language 1 :=
  (⌜GraphSyntax.graphMembershipDef⌝ : Bootstrapping.Semiformula V language 2).subst ![#'0,cl target]

noncomputable def polynomialMemberFormula (term : ArithmeticSemiterm Empty 4)
    (marker : Bootstrapping.Term V language) (arguments : Fin 4 → Bootstrapping.Term V language)
    (target : Bootstrapping.Term V language) : Bootstrapping.Formula V language :=
  (⌜polynomialMemberDef term⌝ : Bootstrapping.Semiformula V language 6).subst
    ![marker,arguments 0,arguments 1,arguments 2,arguments 3,target]

theorem polynomialGraphFormula_free (term : ArithmeticSemiterm Empty 4)
    (marker : Bootstrapping.Term V language) (arguments : Fin 4 → Bootstrapping.Term V language) :
    (polynomialGraphFormula term marker arguments).free =
      (⌜closedGraph fixedNumeralInterpretation term⌝ : Bootstrapping.Semiformula V language 6).subst
        ![&'0,marker.shift,(arguments 0).shift,(arguments 1).shift,(arguments 2).shift,(arguments 3).shift] := by
  simp [polynomialGraphFormula,Bootstrapping.Semiformula.free,
    Bootstrapping.Semiformula.shift_substs,Bootstrapping.Semiformula.substs_substs]

theorem polynomialGraphFormula_twice (term : ArithmeticSemiterm Empty 4)
    (marker : Bootstrapping.Term V language) (arguments : Fin 4 → Bootstrapping.Term V language)
    (output : Bootstrapping.Term V language) :
    (polynomialGraphFormula term marker arguments).shift.shift.subst ![output] =
      (⌜closedGraph fixedNumeralInterpretation term⌝ : Bootstrapping.Semiformula V language 6).subst
        ![output,marker.shift.shift,(arguments 0).shift.shift,(arguments 1).shift.shift,
          (arguments 2).shift.shift,(arguments 3).shift.shift] := by
  simp [polynomialGraphFormula,Bootstrapping.Semiformula.shift_substs,
    Bootstrapping.Semiformula.substs_substs]

theorem fixedMemberFormula_twice (target output : Bootstrapping.Term V language) :
    (fixedMemberFormula target).shift.shift.subst ![output] =
      (⌜GraphSyntax.graphMembershipDef⌝ : Bootstrapping.Semiformula V language 2).subst
        ![output,target.shift.shift] := by
  simp [fixedMemberFormula,Bootstrapping.Semiformula.shift_substs,
    Bootstrapping.Semiformula.substs_substs]

theorem polynomialMemberFormula_eq (term : ArithmeticSemiterm Empty 4)
    (marker : Bootstrapping.Term V language) (arguments : Fin 4 → Bootstrapping.Term V language)
    (target : Bootstrapping.Term V language) :
    polynomialMemberFormula term marker arguments target =
      ∃¹ (polynomialGraphFormula term marker arguments ⋏ fixedMemberFormula target) := by
  simp [polynomialMemberFormula,polynomialMemberDef,polynomialGraphFormula,fixedMemberFormula,
    Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,SemitermVec.q,
    Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail]

theorem readFormula_eq (marker target : Bootstrapping.Term V language) (number : V) :
    LocalValuation.readFormula marker target number =
      ∃¹ (valueFormula fixedNumeralInterpretation marker number ⋏ fixedMemberFormula target) := by
  ext
  simp [LocalValuation.readFormula,LocalValuation.readCode,fixedMemberFormula,tmpl_val,un]

variable {T : Theory language} [T.Δ₁]
variable (stock : ∀ sentence ∈ calculationSentences, T ⊢ sentence)
include stock

theorem polynomial_membership (term : ArithmeticSemiterm Empty 4)
    (coherence : T ⊢ polynomialCoherenceSentence term) (numbers : Fin 4 → V)
    (condition : Bootstrapping.Formula V language)
    (marker : Bootstrapping.Term V language) (arguments : Fin 4 → Bootstrapping.Term V language)
    (inputs : ∀ i, T.internalize V ⊢ condition 🡒 numeralAt fixedNumeralInterpretation marker (numbers i) (arguments i))
    (target : Bootstrapping.Term V language) :
    T.internalize V ⊢ condition 🡒
      (LocalValuation.readFormula marker target (term.val numbers Empty.elim) 🡘
        polynomialMemberFormula term marker arguments target) := by
  rw [readFormula_eq,polynomialMemberFormula_eq]
  apply OpenTuring.FirstOrder.InternalGraphMembership.exists_graph_iff
    (numeral_exists stock marker (term.val numbers Empty.elim))
  · have shiftedInputs (i : Fin 4) := TProof.shift! (inputs i)
    simp only [Bootstrapping.Semiformula.shift_imp,numeralAt_shift] at shiftedInputs
    have computed := polynomial_graph stock term numbers condition.shift marker.shift
      (fun i => (arguments i).shift) shiftedInputs (&'0)
    rw [polynomialGraphFormula_free]
    simpa [valueFormula,Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_substs,
      Matrix.fun_eq_vec_four (fun i => (arguments i).shift)] using computed
  · have shiftedInputs (i : Fin 4) := TProof.shift! (TProof.shift! (inputs i))
    simp only [Bootstrapping.Semiformula.shift_imp,numeralAt_shift] at shiftedInputs
    have coherent := polynomial_coherence stock term coherence numbers condition.shift.shift marker.shift.shift
      (fun i => (arguments i).shift.shift) shiftedInputs (&'1) (&'0) target.shift.shift
    rw [polynomialGraphFormula_twice,polynomialGraphFormula_twice,
      fixedMemberFormula_twice,fixedMemberFormula_twice]
    simpa only [Matrix.fun_eq_vec_four (fun i => (arguments i).shift.shift)] using coherent

end OpenTuring.Theory.NFU.Foundation.PartitionNumerals
