module
public import OpenTuring.Theory.NFU.Foundation.RefutationReading

/-! Eliminate the free truth parameter in the internal refutation reading.
The result denies the actual existential source formula for a bounded
satisfaction witness, at one internally computed numeral cutoff. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.RefutationReading
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open OpenTuring.Arithmetic.Interpretation
open NumeralPrinter NumeralPrinter.Polynomial PartitionNumerals ClauseDischarge
open OpenTuring.FirstOrder.InternalQuantifiers
open _root_.FFL.FirstOrder.Entailment
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open scoped OpenTuring.Arithmetic.Interpretation.ProofTactics
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := language)
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := language)

noncomputable def fixedSatBody (cutoff : Bootstrapping.Term V language) :
    Bootstrapping.Semiformula V language 1 :=
  (⌜GraphSyntax.graphFixedDef⌝ : Bootstrapping.Semiformula V language 1) ⋏
    (⌜FiniteSatisfaction.satDef⌝ : Bootstrapping.Semiformula V language 2).subst ![#'0,cl cutoff]

noncomputable def existsSatFormula (cutoff : Bootstrapping.Term V language) :
    Bootstrapping.Formula V language :=
  (⌜FiniteSatisfaction.existsSatDef⌝ : Bootstrapping.Semiformula V language 1).subst ![cutoff]

theorem existsSatFormula_eq (cutoff : Bootstrapping.Term V language) :
    existsSatFormula cutoff = ∃¹ fixedSatBody cutoff := by
  simp [existsSatFormula,FiniteSatisfaction.existsSatDef,fixedSatBody,
    Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,SemitermVec.q,
    Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail]

theorem fixedSatBody_free (cutoff : Bootstrapping.Term V language) :
    (fixedSatBody cutoff).free = fixedFormula (&'0) ⋏ satFormula (&'0) cutoff.shift := by
  simp [fixedSatBody,fixedFormula,satFormula,Bootstrapping.Semiformula.free,
    Bootstrapping.Semiformula.shift_substs,Bootstrapping.Semiformula.substs_substs]

theorem prop_exclude {U : InternalTheory V language} {A B C : Bootstrapping.Formula V language}
    (proof : U ⊢ ∼(A ⋏ (B ⋏ C))) : U ⊢ A 🡒 (B ⋏ C) 🡒 ⊥ := by
  cl_prover [proof]

theorem exclude_exists {U : InternalTheory V language} {bound : V}
    (proof : U ⊢ ∼condition bound (&'2) (&'0) (&'1)) :
    U ⊢ numeralAt fixedNumeralInterpretation (&'1) bound (&'0) 🡒
      existsSatFormula (&'0) 🡒 ⊥ := by
  rw [existsSatFormula_eq]
  apply exs_imp_ctx!
  rw [fixedSatBody_free]
  simp only [numeralAt_shift,Bootstrapping.Semiterm.shift_fvar,
    Bootstrapping.Semiformula.shift_falsum,zero_add,one_add_one_eq_two]
  exact prop_exclude proof

variable {T : Theory language} [T.Δ₁]

theorem refutation_excludes_exists
    (stock : ∀ sentence ∈ FiniteReadingStock.sentences, T ⊢ sentence)
    (refutation : Provable NF.FiniteAxioms.theory (^⊥ : V)) :
    ∃ bound : V, T.internalize V ⊢ numeralAt fixedNumeralInterpretation (&'1) bound (&'0) 🡒
      existsSatFormula (&'0) 🡒 ⊥ := by
  obtain ⟨bound,proof⟩ := refutation_excludes_witness stock refutation
  exact ⟨bound,exclude_exists proof⟩

end OpenTuring.Theory.NFU.Foundation.RefutationReading
