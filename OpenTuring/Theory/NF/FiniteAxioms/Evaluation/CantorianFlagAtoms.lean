module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianEvaluation
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.WindowAtoms

/-! A numerical flag atom reads exactly the concrete restricted-relation
condition at its four-stage context. This local equivalence can be used
at any centre where homogeneous atomic truth is available. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower OpenTuring.SetTheory.Recursion
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open OpenTuring.Encoding.Pairing.Square
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {ladder : ClosedLadder order} {top : Ordinal V}
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {placement : V} {base : arithmeticTranslation.Model V}

theorem Window.flag_atom (window : Window top placement base) (index : Fin 3) (first second : N) :
    InternalAtoms.truth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement (Tags.evenCode first (Numerical.binaryValue (OperationTag.flag index) first second)).val
        (position base 4).val ↔
    CantorianSelectors.Context.condition ladder top index (contextAt placement base 5
      (evalAt ladder top placement base first 4) (evalAt ladder top placement base second 4)) := by
  have atomic := window.member_atom (ladder := ladder) first
    (Numerical.binaryValue (OperationTag.flag index) first second) 4
  change InternalAtoms.truth _ _ placement _ (position base 4).val ↔
    evalAt ladder top placement base first 4 ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (evalAt ladder top placement base (Numerical.binaryValue (OperationTag.flag index) first second) 5)
        (level placement base 4) at atomic
  rw [window.eval_flag] at atomic
  have lower : SelectorContext.level 4 (contextAt placement base 5
      (evalAt ladder top placement base first 4) (evalAt ladder top placement base second 4)) = level placement base 4 :=
    window.context_level 5 4 4 rfl _ _
  have upper : SelectorContext.level 5 (contextAt placement base 5
      (evalAt ladder top placement base first 4) (evalAt ladder top placement base second 4)) = level placement base 5 :=
    window.context_level 5 5 5 rfl _ _
  have reading := CantorianSelectors.guarded_flag_reads ladder top index
    (context := contextAt placement base 5 (evalAt ladder top placement base first 4) (evalAt ladder top placement base second 4))
    (point := evalAt ladder top placement base first 4)
    (upper.symm ▸ window.slice.bounded 5) (upper.symm ▸ window.slice.proper 5)
    (lower.symm ▸ window.slice.proper 4) (lower.symm ▸ upper.symm ▸ window.increasing 4)
    (lower.symm ▸ window.eval_typed first 4)
  rw [lower] at reading
  exact atomic.trans reading

theorem Window.common_flag (window : Window top placement base)
    {cutoff lower upper : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff lower upper truth)
    (index : Fin 3) (first second : N)
    (bounded : Tags.evenCode first (Numerical.binaryValue (OperationTag.flag index) first second) < cutoff)
    (after : lower ≤ position base 4) (before : position base 4 ≤ upper) :
    truth (Tags.evenCode first (Numerical.binaryValue (OperationTag.flag index) first second)) ↔
    CantorianSelectors.Context.condition ladder top index (contextAt placement base 5
      (evalAt ladder top placement base first 4) (evalAt ladder top placement base second 4)) :=
  (common bounded after before).trans (window.flag_atom index first second)

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
