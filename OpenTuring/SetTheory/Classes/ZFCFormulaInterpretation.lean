module
public import OpenTuring.SetTheory.Classes.ClassFormulaInterpretation
public import OpenTuring.SetTheory.Forcing.ZFC

/-! Ordinary-model specialization of the generic class-formula interpretation. -/
@[expose] public section

namespace OpenTuring.SquareRepresentation.SetContextWithChoice.OrdinaryContext

open OpenTuring.Calculus.RelationEquations

open OpenTuring.Logic.FirstOrder
variable {V : Type v} {E : V → V → Prop} (h : ZFCModel E) (inhabited : Nonempty V)

theorem base_definition {n : Nat} (f : Expanded.Formula V) (scope : Expanded.Bound f n) :
    (underlying h inhabited).square.Definable n
      (fun s => Expanded.eval E (fun _ _ => False) id f s) :=
  Expanded.ClassRelation.interpret_formula f scope

end OpenTuring.SquareRepresentation.SetContextWithChoice.OrdinaryContext
