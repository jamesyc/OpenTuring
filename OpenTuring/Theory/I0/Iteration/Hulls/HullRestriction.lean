module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.SetTheory.Classes.Coded.DefinableHull
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassRestrictions
public import OpenTuring.SetTheory.Classes.Coded.SmallStageCovers

public section


open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Fixing the stage and its ordinal parameter fixes the hull as a set. -/
theorem Witness.classMap_fixes_definable_hull {height κ W X U graph : V}
    (w : Witness height κ W X U graph) [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {s p : ConstructiblePoint X} (stage : w.classMap s = s) (param : w.classMap p = p) :
    let C := basePoint X
    let H := definableHull (insert p (insert C C)) s
    w.classMap H = H := by
  let C := basePoint X
  let j := w.classMap
  have mapsInsert (a b : ConstructiblePoint X) : j (insert a b) = insert (j a) (j b) :=
    SetTheoryMap.preservesFunction w.classMap_elementary insert.defined ![a, b]
  have mapped := SetTheoryMap.preservesFunction w.classMap_elementary definableHull_defines ![insert p (insert C C), s]
  change j (definableHull (insert p (insert C C)) s) = definableHull (j (insert p (insert C C))) (j s) at mapped
  simpa only [mapsInsert, w.classMap_carrier, stage, param, j, C] using mapped

end OpenTuring.Theory.I0.Iteration
