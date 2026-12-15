module
import OpenTuring.Theory.NFU.Partition

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.PAInduction OpenTuring.Theory.ZF.Axioms

open OpenTuring.Theory.NFU OpenTuring.SetTheory.Cantorian

example {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
    (model : SetModel S E) (cs : Axiom E) (n : model.FixedPoint)
    (previous : (model.fixedSquareContext cs).PartitionProperty n) :
    (model.fixedSquareContext cs).PartitionProperty ((model.fixedSquareContext cs).succ n) :=
  model.fixed_partition_succ cs previous
