module
import OTAxiomCheck
import OpenTuring.Theory.NFU.Foundation.BankPrinter

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NFU.Foundation.BankPrinter.with_height,
  `OpenTuring.Theory.NFU.Foundation.BankPrinter.exists_satisfaction]

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open OpenTuring.Theory.NFU.Foundation
open OpenTuring.Arithmetic.Interpretation
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {T : Theory language} [T.Δ₁]
    (stock : ∀ sentence ∈ FiniteReadingStock.sentences, T ⊢ sentence)
    (bridgeStock : ∀ sentence ∈ HeightBridge.sentences, T ⊢ sentence)
    (bank : T ⊢ FiniteSatisfaction.bankSentence)
    (number : V) (marker cutoff : Bootstrapping.Term V language) :
    T.internalize V ⊢ NumeralPrinter.Polynomial.numeralAt fixedNumeralInterpretation marker number cutoff 🡒
      (⌜FiniteSatisfaction.existsSatDef⌝ : Bootstrapping.Semiformula V language 1).subst ![cutoff] :=
  BankPrinter.exists_satisfaction stock bridgeStock bank number marker cutoff
