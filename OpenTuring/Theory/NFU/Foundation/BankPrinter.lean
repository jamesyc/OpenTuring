module
public import OpenTuring.Theory.NFU.Foundation.HeightBridge
public import OpenTuring.Theory.NFU.Foundation.FiniteReadingStock
public import OpenTuring.FirstOrder.InternalExistentialInputs

/-! Applying the concrete finite-bank sentence at arbitrary internal
numerals. The polynomial height and its partition proof are produced by the
existing numeral calculator. The only bank assumption is an ordinary proof
of the explicitly defined bank sentence; this module does not assert it. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.BankPrinter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open OpenTuring.Arithmetic.Interpretation
open NumeralPrinter NumeralPrinter.Polynomial PartitionNumerals
open OpenTuring.FirstOrder.InternalQuantifiers
open _root_.FFL.FirstOrder.Entailment
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open scoped OpenTuring.Arithmetic.Interpretation.ProofTactics

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def numberFormula {n : Nat} (value : Bootstrapping.Semiterm V language n) :
    Bootstrapping.Semiformula V language n :=
  (⌜FiniteSatisfaction.numberDef⌝ : Bootstrapping.Semiformula V language 1).subst ![value]

noncomputable def partitionFormula {n : Nat} (value : Bootstrapping.Semiterm V language n) :
    Bootstrapping.Semiformula V language n :=
  (⌜PartitionSyntax.partitionDef⌝ : Bootstrapping.Semiformula V language 1).subst ![value]

noncomputable def heightFormula {n : Nat} (height cutoff : Bootstrapping.Semiterm V language n) :
    Bootstrapping.Semiformula V language n :=
  (⌜FiniteSatisfaction.heightDef⌝ : Bootstrapping.Semiformula V language 2).subst ![height,cutoff]

noncomputable def existsSatFormula {n : Nat} (cutoff : Bootstrapping.Semiterm V language n) :
    Bootstrapping.Semiformula V language n :=
  (⌜FiniteSatisfaction.existsSatDef⌝ : Bootstrapping.Semiformula V language 1).subst ![cutoff]

@[simp] theorem existsSatFormula_shift {n : Nat} (cutoff : Bootstrapping.Semiterm V language n) :
    (existsSatFormula cutoff).shift = existsSatFormula cutoff.shift := by
  simp [existsSatFormula,Bootstrapping.Semiformula.shift_substs]

variable {T : Theory language} [T.Δ₁]
variable (stock : ∀ sentence ∈ FiniteReadingStock.sentences, T ⊢ sentence)
variable (bridgeStock : ∀ sentence ∈ HeightBridge.sentences, T ⊢ sentence)
variable (bank : T ⊢ FiniteSatisfaction.bankSentence)
include stock bridgeStock bank

local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := language)
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := language)

theorem with_height (number : V) (marker cutoff height : Bootstrapping.Term V language) :
    T.internalize V ⊢ numeralAt fixedNumeralInterpretation marker number cutoff 🡒
      numeralAt fixedNumeralInterpretation marker
        (FiniteSatisfaction.heightTerm.val ![number] Empty.elim) height 🡒
      existsSatFormula cutoff := by
  have calculation := FiniteReadingStock.calculation_stock stock
  have cutoffPredicate := TProof.specialize! (numeral_predicate calculation marker number) cutoff
  have heightPredicate := TProof.specialize! (numeral_predicate calculation marker
    (FiniteSatisfaction.heightTerm.val ![number] Empty.elim)) height
  nrm at cutoffPredicate heightPredicate
  have split (point : Bootstrapping.Term V language) := TProof.specialize!
    (by
      simpa [HeightBridge.predicateSplitSentence] using
        (internal_provable_of_outer_provable (V := V)
          (bridgeStock HeightBridge.predicateSplitSentence (by simp [HeightBridge.sentences])))) point
  simp [Sentence.typed_quote_def] at split
  have heightLaw := TProof.specialize₃!
    (by
      simpa [HeightBridge.heightSentence] using
        (internal_provable_of_outer_provable (V := V)
          (bridgeStock HeightBridge.heightSentence (by simp [HeightBridge.sentences])))) height cutoff marker
  simp [Sentence.typed_quote_def,Bootstrapping.Semiformula.substs_substs,
    Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail] at heightLaw
  have polynomial : T.internalize V ⊢ numeralAt fixedNumeralInterpretation marker number cutoff 🡒
      numeralAt fixedNumeralInterpretation marker
        (FiniteSatisfaction.heightTerm.val ![number] Empty.elim) height 🡒
      (⌜closedGraph fixedNumeralInterpretation FiniteSatisfaction.heightTerm⌝ :
        Bootstrapping.Semiformula V language 3).subst ![height,marker,cutoff] := by
    rw [closedGraph_at]
    apply calculate (calculation_predicateFacts calculation) (calculation_existenceFacts calculation)
      (calculation_functionFacts calculation) (calculation_additionFacts calculation)
      (calculation_multiplicationFacts calculation) FiniteSatisfaction.heightTerm ![number]
      (numeralAt fixedNumeralInterpretation marker number cutoff) marker ![cutoff]
    intro i
    rw [Fin.fin_one_eq_zero i]
    exact Entailment.C_id
  have bankCutoff := TProof.specialize!
    (by
      simpa [FiniteSatisfaction.bankSentence] using
        (internal_provable_of_outer_provable (V := V) bank)) cutoff
  simp [Sentence.typed_quote_def,SemitermVec.q,Bootstrapping.Semiformula.substs_substs,
    Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail] at bankCutoff
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  have c : [numeralAt fixedNumeralInterpretation marker
      (FiniteSatisfaction.heightTerm.val ![number] Empty.elim) height,
    numeralAt fixedNumeralInterpretation marker number cutoff] ⊢[T.internalize V]
      numeralAt fixedNumeralInterpretation marker number cutoff := Entailment.FiniteContext.by_axm₁
  have h : [numeralAt fixedNumeralInterpretation marker
      (FiniteSatisfaction.heightTerm.val ![number] Empty.elim) height,
    numeralAt fixedNumeralInterpretation marker number cutoff] ⊢[T.internalize V]
      numeralAt fixedNumeralInterpretation marker
        (FiniteSatisfaction.heightTerm.val ![number] Empty.elim) height := Entailment.FiniteContext.by_axm₀
  have pc := Entailment.FiniteContext.of' cutoffPredicate ⨀ c
  have ph := Entailment.FiniteContext.of' heightPredicate ⨀ h
  have nc := Entailment.K_left (Entailment.FiniteContext.of' (split cutoff) ⨀ pc)
  have nh := Entailment.K_left (Entailment.FiniteContext.of' (split height) ⨀ ph)
  have partition := Entailment.K_right (Entailment.FiniteContext.of' (split height) ⨀ ph)
  have graph := Entailment.FiniteContext.of' polynomial ⨀ c ⨀ h
  have calculated := Entailment.K_right (Entailment.FiniteContext.of' heightLaw ⨀ nc ⨀ nh) ⨀ graph
  have atHeight := TProof.specialize_with_ctx!
    (Entailment.FiniteContext.of' bankCutoff ⨀ nc) height
  simp [Bootstrapping.Semiformula.substs_substs,
    Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail] at atHeight
  simpa only [existsSatFormula,Sentence.typed_quote_def] using atHeight ⨀ nh ⨀ calculated ⨀ partition

theorem exists_satisfaction (number : V) (marker cutoff : Bootstrapping.Term V language) :
    T.internalize V ⊢ numeralAt fixedNumeralInterpretation marker number cutoff 🡒 existsSatFormula cutoff := by
  refine ?_ ⨀ numeral_exists (FiniteReadingStock.calculation_stock stock) marker
    (FiniteSatisfaction.heightTerm.val ![number] Empty.elim)
  unfold valueFormula
  apply exs_imp!
  nrm
  exact Entailment.C_swap (with_height stock bridgeStock bank number marker.shift cutoff.shift (&'0))

end OpenTuring.Theory.NFU.Foundation.BankPrinter
