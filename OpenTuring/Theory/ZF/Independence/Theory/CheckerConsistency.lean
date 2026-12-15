module
public import OpenTuring.Theory.ZF.Independence.Theory.Absorption
public import OpenTuring.SetTheory.CalculusSoundness
public import OpenTuring.Calculus.SevenHead.Internal.StandardTrace
public import OpenTuring.SetTheory.ModelExistence

/-! # From a companion refutation to the seven-head falsity code

Use the same compiler twice: on ordinary proof codes for consistency and
on potentially nonstandard proof codes for the incompleteness argument. -/
@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory FFL.Entailment
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open OpenTuring.Arithmetic.Interpretation

namespace OpenTuring.Theory.ZF
open OpenTuring.Halting

/-- The calibrated arithmetic theory's internal refutations compile into proofs
of the falsity code in the seven-head checker. -/
theorem checker_of_internal_refutation (ι : Interp ℒₛₑₜ) (hF : InterpFacts ι theoryU) (hMk : theoryU ⊢ OpenTuring.Arithmetic.Interpretation.markerSentence ι)
    {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (h : Bootstrapping.Provable (theoryT ι) (^⊥ : V)) : D.val.Evalb ![(1 : V)] := by
  obtain ⟨x, hx⟩ := stage_one (theoryT ι) hF (axStep ι) h
  have hex := marker_sequent (V := V) ι hMk
  have hU : Bootstrapping.Provable theoryU (^⊥ : V) := refute_of_marker_proof ι hex hx
  exact (provRules (M := V)).refutation theoryU
    (fun p hp m => D_craig ((mem_craig_iff ℒₛₑₜ OpenTuring.Arithmetic.CodeFunction.identity p).mp hp) m) hU

end OpenTuring.Theory.ZF

namespace OpenTuring.Halting
open OpenTuring.Independence OpenTuring.Calculus.SevenHead.Codes

/-- Even the standard instance of the compiler suffices for consistency:
a finite refutation in the companion would prove the code for `x₀ ∈ x₀`. -/
theorem consistent [Consistent (𝗭𝗙 : SetTheory)] : Consistent (theoryT tmpl) := by
  apply consistent_iff_unprovable_bot.mpr
  intro contradiction
  have proof : Bootstrapping.Provable (theoryT tmpl) (^⊥ : ℕ) := by
    simpa only [Sentence.quote_falsum] using internalize_provability (V := ℕ) contradiction
  have bad : CProv 1 :=
    OpenTuring.Theory.ZF.checker_of_internal_refutation tmpl interpFacts markAx_U proof
  obtain ⟨V, _, _, _⟩ := exists_zf_model
  exact (evalCode_one_false (fun x y : V => x ∈ y) (fun x => mem_irrefl x) (fun _ => ∅)).mp
    (exact_true (exactProvable_of_cprov bad) (V := V) (fun _ => ∅))

end OpenTuring.Halting
