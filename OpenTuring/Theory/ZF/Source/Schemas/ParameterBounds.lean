module
public import OpenTuring.Theory.ZF.Source.Schemas.Definitions

open OpenTuring.Logic.Membership
@[expose] public section
namespace OpenTuring.SetTheory.Representation

def parameterBound : Formula → Nat
 | .bot => 0
 | .mem i j => max i j + 1
 | .eq i j => max i j + 1
 | .and a b => max (parameterBound a) (parameterBound b)
 | .or a b => max (parameterBound a) (parameterBound b)
 | .imp a b => max (parameterBound a) (parameterBound b)
 | .all a => parameterBound a
 | .ex a => parameterBound a

theorem parameterBound_valid (a : Formula) : Bound a (parameterBound a) := by
 induction a with
 | bot => trivial
 | mem i j => simp [Bound,parameterBound]; omega
 | eq i j => simp [Bound,parameterBound]; omega
 | and a b ia ib => exact ⟨ia.mono (Nat.le_max_left _ _),ib.mono (Nat.le_max_right _ _)⟩
 | or a b ia ib => exact ⟨ia.mono (Nat.le_max_left _ _),ib.mono (Nat.le_max_right _ _)⟩
 | imp a b ia ib => exact ⟨ia.mono (Nat.le_max_left _ _),ib.mono (Nat.le_max_right _ _)⟩
 | all a ia => exact ia.mono (by simp [parameterBound])
 | ex a ia => exact ia.mono (by simp [parameterBound])

end OpenTuring.SetTheory.Representation
