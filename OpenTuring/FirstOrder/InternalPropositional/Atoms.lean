module
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import OpenTuring.Arithmetic.FullInduction

/-! Atomic assignments for internally coded propositional substitution.
An assignment supplies a fixed arithmetic graph for its formula-code
function and proves that every source atom receives a target formula. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalPropositional
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

structure AtomAssignment (Source Target : Language)
    [Source.Encodable] [Source.LORDefinable] [Target.Encodable] [Target.LORDefinable]
    (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] where
  graph : 𝚺ᴬ₁.Semisentence 4
  value : V → V → V → V
  defined : 𝚺ᴬ₁-Function₃ value via graph
  formed {arity symbol arguments} : Source.IsRel arity symbol →
    IsUTermVec Source arity arguments → IsFormula Target (value arity symbol arguments)

namespace AtomAssignment
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {S T : Language} [S.Encodable] [S.LORDefinable] [T.Encodable] [T.LORDefinable]

/-- A fixed assignment of all source parameters, for example to a zero
constant, makes the atomic reading invariant under parameter renaming. -/
def ShiftInvariant (a : AtomAssignment S T V) : Prop :=
  ∀ arity symbol arguments, S.IsRel arity symbol → IsUTermVec S arity arguments →
    a.value arity symbol (termShiftVec S arity arguments) = a.value arity symbol arguments

end AtomAssignment
end OpenTuring.FirstOrder.InternalPropositional
