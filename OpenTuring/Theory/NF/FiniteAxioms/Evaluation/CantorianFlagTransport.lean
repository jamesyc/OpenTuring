module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianRelationData

/-! Transport of concrete relation conditions between positions with the
same bounded atomic truth. Only the flag centres need lie in the common
truth interval; the enclosing geometric windows may extend beyond it. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open OpenTuring.Encoding.Pairing.Square
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {ladder : ClosedLadder order} {top : Ordinal V}
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {placement : V} {base : arithmeticTranslation.Model V}

theorem Window.common_flag_condition (window : Window top placement base)
    {cutoff lower upper : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff lower upper truth)
    (index : Fin 3) (graph object : N)
    (bounded : Tags.evenCode graph (Numerical.binaryValue (OperationTag.flag index) graph (frameCode object)) < cutoff)
    (after : lower ≤ position base 4) (before : position base 4 ≤ upper) :
    truth (Tags.evenCode graph (Numerical.binaryValue (OperationTag.flag index) graph (frameCode object))) ↔
      CantorianSelectors.Context.condition ladder top index (flagContext ladder top placement base graph object) := by
  exact window.common_flag common index graph (frameCode object) bounded after before

theorem Window.transfer_flags (window : Window top placement base)
    {otherBase cutoff lower upper : N} {truth : N → Prop}
    (other : Window top placement otherBase)
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff lower upper truth)
    (graph object : N)
    (bounded : ∀ index : Fin 3, Tags.evenCode graph
      (Numerical.binaryValue (OperationTag.flag index) graph (frameCode object)) < cutoff)
    (after : lower ≤ position base 4) (before : position base 4 ≤ upper)
    (otherAfter : lower ≤ position otherBase 4) (otherBefore : position otherBase 4 ≤ upper)
    (flags : ∀ index, CantorianSelectors.Context.condition ladder top index
      (flagContext ladder top placement base graph object)) :
    ∀ index, CantorianSelectors.Context.condition ladder top index
      (flagContext ladder top placement otherBase graph object) := by
  intro index
  apply (other.common_flag_condition common index graph object (bounded index) otherAfter otherBefore).mp
  exact (window.common_flag_condition common index graph object (bounded index) after before).mpr (flags index)

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
