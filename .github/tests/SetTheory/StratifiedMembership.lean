module
import OpenTuring.SetTheory.Membership.InterpretedGraphs
import OpenTuring.SetTheory.Graphs.PowersetLifting

/-! Canonical membership interfaces work for a relation with only the named
capabilities and do not import NF or NFU model adapters. -/
set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NF.Semantics
assert_not_imported OpenTuring.Theory.NFU.Semantics OpenTuring.Theory.NF.Definability

open OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership

example {V : Type u} [Nonempty V] {E R : V → V → Prop}
    (defined : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1))) :
    Definable E (fun _ : Fin 3 => 0) (fun args => At R (args 0) (args 1) (args 2)) :=
  defined.interpretedAt 0 1 2 rfl rfl

example {V : Type u} {S : V → Prop} {E : V → V → Prop} (graphs : PowerGraphs S E) (a : V) :
    Equinumerous E (graphs.singletons (graphs.powerset a)) (graphs.powerset (graphs.singletons a)) :=
  graphs.singletons_powerset_exchange a
