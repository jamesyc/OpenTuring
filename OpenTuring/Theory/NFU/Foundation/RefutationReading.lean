module
public import OpenTuring.Theory.NFU.Foundation.ClauseInstances
public import OpenTuring.Theory.NF.FiniteAxioms.LocalBounds
public import OpenTuring.FirstOrder.InternalProof.FiniteElimination

/-! An actual internal refutation of the finite NF presentation rules out
one bounded source satisfaction witness. The numerical bound is extracted
from the internally finite Herbrand expansion. This statement does not
assume existence of a source satisfaction witness. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.RefutationReading
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open OpenTuring.Arithmetic.Interpretation
open NumeralPrinter NumeralPrinter.Polynomial PartitionNumerals ClauseDischarge FiniteMatrixReading
open OpenTuring.FirstOrder.InternalProof
open _root_.FFL.FirstOrder.Entailment
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- The free parameters are the truth witness at zero, its cutoff at one,
and the numeral printer's marker at two. This order permits successive
existential elimination of the truth witness and cutoff. -/
noncomputable def witnessReadGraph : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “result n. ∃ marker truth,
    !qqFvarDef marker 2 ∧ !qqFvarDef truth 0 ∧ !LocalValuation.readCodeGraph result marker truth n”

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := language)

noncomputable def witnessRead (n : V) : V := LocalValuation.readCode ^&2 ^&0 n

instance witnessRead_defined : 𝚺ᴬ₁-Function₁ (witnessRead : V → V) via witnessReadGraph :=
  .mk fun values => by
    simp [witnessReadGraph,witnessRead,LocalValuation.readCode_defined.iff]

theorem witnessRead_formed (n : V) : IsFormula language (witnessRead n) :=
  LocalValuation.readCode_formed (by simp) (by simp) n

noncomputable def condition (bound : V) (marker truth cutoff : Bootstrapping.Term V language) :
    Bootstrapping.Formula V language :=
  numeralAt fixedNumeralInterpretation marker bound cutoff ⋏
    (fixedFormula truth ⋏ satFormula truth cutoff)

theorem prop_condition {U : InternalTheory V language}
    {A B C D : Bootstrapping.Formula V language}
    (proof : U ⊢ A 🡒 B 🡒 C 🡒 D) : U ⊢ (A ⋏ (B ⋏ C)) 🡒 ∼∼D := by
  cl_prover [proof]

variable {T : Theory language} [T.Δ₁]

theorem refutation_excludes_witness
    (stock : ∀ sentence ∈ FiniteReadingStock.sentences, T ⊢ sentence)
    (refutation : Provable NF.FiniteAxioms.theory (^⊥ : V)) :
    ∃ bound : V, T.internalize V ⊢ ∼condition bound (&'2) (&'0) (&'1) := by
  obtain ⟨result,bound,proof,instances⟩ :=
    NF.FiniteAxioms.LocalReading.read_bounded_refutation witnessRead witnessReadGraph
      witnessRead_defined witnessRead_formed refutation
  refine ⟨bound,conditional_eliminate _ (logical_derivable proof.derivable) ?_⟩
  intro q member
  obtain ⟨clause,_,arguments,eq,bounds⟩ := instances q.val member
  have exactFormula : q = ∼numericMatrix (&'2) (&'0) (NF.FiniteAxioms.Syntax.body clause)
      (fun i => NF.FiniteAxioms.LocalTerms.term 0 (arguments i).val) := by
    apply Bootstrapping.Semiformula.ext
    rw [Bootstrapping.Semiformula.val_neg,numericMatrix_val]
    exact eq
  rw [exactFormula]
  exact prop_condition (read_clause stock clause _ (&'2) (&'0) (&'1) bounds)

end OpenTuring.Theory.NFU.Foundation.RefutationReading
