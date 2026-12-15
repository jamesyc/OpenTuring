module
public import OpenTuring.Logic.Refutation
public import OpenTuring.Theory.ZF.FoundationModels
public import OpenTuring.Theory.ZF.Independence.Theory.Refutation
public import OpenTuring.Theory.ZF.Independence.Theory.CheckerConsistency

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Theory.ZF
open OpenTuring.FirstOrder (DirectTranslation)

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory FFL.Entailment
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open OpenTuring.Halting OpenTuring.OmegaInterpretation OpenTuring.Arithmetic.Interpretation

/-- For any source sentence H, a checker-to-H implication on the naturals of
each ZF model transports a source proof of ¬H to a proof of Con(T) in T. -/
theorem consistency_of_checker_implication {H : OpenTuring.Logic.Membership.Formula}
    (forces : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
      (s : Nat → V), D.val.Evalb ![(1 : arithmeticTranslation.Model V)] →
        OpenTuring.Logic.Membership.eval (fun x y : V => x ∈ y) H s)
    (hn : OpenTuring.Theory.ZF.Provable (OpenTuring.Logic.Membership.Neg H)) :
    theoryT tmpl ⊢ (theoryT tmpl).standardProvability.con := by
  apply absorb
  apply SetTheory.complete.{0}
  intro V _ _ _
  have ht := DirectTranslation.Model.translate_iff (π := arithmeticTranslation) (M := V)
    (σ := (theoryT tmpl).standardProvability.con)
  rw [interpreted_structure_eq_standard (V := V)] at ht
  apply ht.mpr
  let s : Nat → V := fun _ => ∅
  exact OpenTuring.Logic.models_consistency_of_refutation_implies (M := arithmeticTranslation.Model V)
    (theoryT tmpl) (fun h => forces V s (checker_of_internal_refutation tmpl interpFacts markAx_U h))
    (OpenTuring.Logic.Membership.Theory.provable_valid (fun x y : V => x ∈ y)
      (OpenTuring.SetTheory.Representation.NDSemantics.all_source_zf_axioms_valid V) hn s)

/-- The checker-to-sentence implication excludes a proof of the negated
sentence in consistent ordinary ZF. -/
theorem unprovable_neg_of_checker_implication {H : Formula}
    (forces : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
      (s : Nat → V), D.val.Evalb ![(1 : arithmeticTranslation.Model V)] →
        eval (fun x y : V => x ∈ y) H s)
    (consistentZF : OpenTuring.Theory.ZF.Consistent) :
    ¬ Provable (Neg H) := by
  let _ : FFL.Entailment.Consistent (𝗭𝗙 : SetTheory) :=
    consistent_iff_foundation.mp consistentZF
  let _ : FFL.Entailment.Consistent (theoryT tmpl) := OpenTuring.Halting.consistent
  let _ : 𝗜𝚺₁ ⪯ theoryT tmpl := OpenTuring.Halting.base
  exact OpenTuring.Logic.unprovable_of_consistency_transfer (theoryT tmpl)
    (consistency_of_checker_implication forces)

end OpenTuring.Theory.ZF
