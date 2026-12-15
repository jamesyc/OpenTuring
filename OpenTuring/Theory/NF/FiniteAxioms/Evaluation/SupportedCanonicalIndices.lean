module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.HomogeneousWindowIndices
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedColorings
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianFlagRelations

/-! The generic canonical table uses exactly the adjacent member sets
of the concrete supported algebra. This is a literal readback of the
represented evaluation positions. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Order
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

theorem memberSet_eq_membersAt (placement : V) (base object : N) (index : Nat) :
    CanonicalIndices.memberSet (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.members ladder top)
      placement object.val (position base index).val = membersAt ladder top placement base object index := by
  simp only [CanonicalIndices.memberSet,SupportedAlgebra.members,membersAt,evalAt,level,
    position,NaturalOffsets.shift_one,SupportedAlgebra.eval,Nat.cast_add,Nat.cast_one,add_assoc]

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
