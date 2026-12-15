module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianRelationData
public import OpenTuring.Theory.NF.FiniteAxioms.Satisfaction
import Mathlib.Tactic.FinCases

/-! Literal numerical flags and their actual local relation conditions. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower
open OpenTuring.SetTheory.Recursion
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open OpenTuring.Encoding.Pairing.Square
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {ladder : ClosedLadder order} {top : Ordinal V}
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {placement : V} {base : arithmeticTranslation.Model V}

theorem code_image (numbers : Fin 4 → N) (term : Syntax.Term) :
    ClauseBounds.code numbers (Syntax.image term) = imageCode (ClauseBounds.code numbers term) := by
  simp only [Syntax.image,ClauseBounds.code_binary,ClauseBounds.code_zero]
  rfl

theorem code_frame (numbers : Fin 4 → N) (term : Syntax.Term) :
    ClauseBounds.code numbers (Syntax.frame term) = frameCode (ClauseBounds.code numbers term) := by
  simp only [Syntax.frame,Syntax.pair,Syntax.unordered,Syntax.single,Syntax.image,
    ClauseBounds.code_binary,ClauseBounds.code_zero]
  rfl

theorem Window.numeric_flag (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (index : Fin 3) (graph object : N)
    (bounded : Tags.evenCode graph (Numerical.binaryValue (OperationTag.flag index) graph (frameCode object)) < cutoff) :
    (Numerical.signature truth).flag index graph object ↔
      CantorianSelectors.Context.condition ladder top index (flagContext ladder top placement base graph object) := by
  change truth (Tags.evenCode graph (Numerical.binaryValue (OperationTag.flag index) graph (frameCode object))) ↔ _
  exact window.common_flag common index graph (frameCode object) bounded (by simp [position])
    (NaturalWindows.add_on_left (by norm_num : (4 : N) ≤ 5) base)

theorem Window.numeric_flags (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (graph object : N)
    (bounded : ∀ index : Fin 3, Tags.evenCode graph (Numerical.binaryValue (OperationTag.flag index) graph (frameCode object)) < cutoff)
    (flags : (Numerical.signature truth).flags graph object) :
    ∀ index, CantorianSelectors.Context.condition ladder top index (flagContext ladder top placement base graph object) := by
  intro index
  apply (window.numeric_flag common index graph object (bounded index)).mp
  fin_cases index
  · exact flags.1
  · exact flags.2.1
  · exact flags.2.2

theorem flag_bounds {clause : Clause} {numbers : Fin 4 → N} {cutoff : N}
    (bounded : ClauseBounds.Below clause numbers cutoff)
    (included : ∀ index : Fin 3, Numerical.atomTerm .member
      ![Syntax.x,Syntax.f (OperationTag.flag index) Syntax.x (Syntax.frame Syntax.y)] ∈ Numerical.support clause) :
    ∀ index : Fin 3, Tags.evenCode (numbers 0)
      (Numerical.binaryValue (OperationTag.flag index) (numbers 0) (frameCode (numbers 1))) < cutoff := by
  intro index
  have bound := ClauseBounds.member_bound bounded Syntax.x
    (Syntax.f (OperationTag.flag index) Syntax.x (Syntax.frame Syntax.y)) (included index)
  simpa only [ClauseBounds.code_x,ClauseBounds.code_binary,code_frame,ClauseBounds.code_y] using bound

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
