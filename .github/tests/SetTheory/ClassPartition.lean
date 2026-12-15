module
import OpenTuring.SetTheory.Classes.Partition

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Semantics OpenTuring.Theory.NFU.Semantics
assert_not_imported OpenTuring.SetTheory.Cantorian.Sentence

open OpenTuring.SquareRepresentation OpenTuring.Calculus.RelationEquations
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

example : N.PartitionProperty N.empty := N.partition_zero

example (closed : N.ClassComprehension) (recurrence : N.CoherentRecurrence)
    (n : V) (previous : N.PartitionProperty n) : N.PartitionProperty (N.succ n) :=
  N.partition_succ closed recurrence previous

example (closed : N.ClassComprehension) (recurrence : N.CoherentRecurrence)
    (n : Nat) : N.PartitionProperty (N.numeral n) := N.partition_numeral closed recurrence n
