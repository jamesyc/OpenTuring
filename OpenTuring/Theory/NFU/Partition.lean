module
public import OpenTuring.Theory.NFU.ClassRecurrence
public import OpenTuring.SetTheory.Classes.Partition

/-! The class partition successor theorem in the actual fixed-type class
universe of NFU plus full CS. The proof keeps the uniform successor step
separate from external finite iteration, as required for nonstandard models. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Cantorian
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E) (cs : Axiom E)

theorem fixed_partition_zero :
    (model.fixedSquareContext cs).PartitionProperty (model.fixedSquareContext cs).empty :=
  (model.fixedSquareContext cs).partition_zero

theorem fixed_partition_succ {n : model.FixedPoint}
    (previous : (model.fixedSquareContext cs).PartitionProperty n) :
    (model.fixedSquareContext cs).PartitionProperty ((model.fixedSquareContext cs).succ n) :=
  (model.fixedSquareContext cs).partition_succ
    (model.fixed_classComprehension cs) (model.fixed_coherentRecurrence cs) previous

theorem fixed_partition_numeral (n : Nat) :
    (model.fixedSquareContext cs).PartitionProperty ((model.fixedSquareContext cs).numeral n) :=
  (model.fixedSquareContext cs).partition_numeral
    (model.fixed_classComprehension cs) (model.fixed_coherentRecurrence cs) n

end OpenTuring.Theory.NFU.SetModel
