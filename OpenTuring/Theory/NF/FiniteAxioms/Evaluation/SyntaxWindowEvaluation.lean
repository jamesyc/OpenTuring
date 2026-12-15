module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CoreEvaluation
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.ClauseBounds

/-! Compositional readback for the literal singleton, pair, and projection
terms. The numerical constructors remain abstract during rewriting. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower OpenTuring.SetTheory.Supported.Tower.TypedRelations
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open ClauseBounds
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {ladder : ClosedLadder order} {top : Ordinal V}
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {placement : V} {base : arithmeticTranslation.Model V}

theorem Window.eval_single_code (window : Window top placement base) (numbers : Fin 4 → N)
    (term : Syntax.Term) (index : Fin 5) :
    evalAt ladder top placement base (code numbers (Syntax.single term)) (index.val+1) =
      singletonObject (level placement base index.val) (evalAt ladder top placement base (code numbers term) index.val) := by
  simpa only [Syntax.single,code_binary,code_zero] using window.eval_singleton (ladder := ladder) (code numbers term) 0 index

theorem Window.eval_pair_code (window : Window top placement base) (numbers : Fin 4 → N)
    (first second : Syntax.Term) (index : Fin 4) :
    evalAt ladder top placement base (code numbers (Syntax.pair first second)) (index.val+2) =
      orderedObject ladder top (level placement base index.val) (level placement base (index.val+1))
        (level placement base (index.val+2))
        (evalAt ladder top placement base (code numbers first) index.val)
        (evalAt ladder top placement base (code numbers second) index.val) := by
  simpa only [Syntax.pair,Syntax.unordered,Syntax.single,code_binary,code_zero] using
    window.eval_pair (ladder := ladder) (code numbers first) (code numbers second) index

theorem Window.eval_first_code (window : Window top placement base) (numbers : Fin 4 → N)
    (term : Syntax.Term) (index : Fin 4) :
    evalAt ladder top placement base (code numbers (Syntax.first term)) index.val =
      pairProjection ladder top true (level placement base index.val) (level placement base (index.val+1))
        (level placement base (index.val+2)) (evalAt ladder top placement base (code numbers term) (index.val+2)) := by
  simpa only [Syntax.first,code_binary,code_zero] using
    window.eval_firstProjection (ladder := ladder) (code numbers term) 0 index

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
