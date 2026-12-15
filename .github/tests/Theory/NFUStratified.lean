module
import OpenTuring.Theory.NFU.TypeRaising
import OpenTuring.Theory.NFU.PowerCardinals
import OpenTuring.Theory.NFU.Closure
import OpenTuring.Logic.StratifiedDefinitions.Relations
import OpenTuring.Logic.StratifiedDefinitions.FinitePredicates

/-! NFU constructions use shared formulas but never pure NF comprehension.
Singleton images are available without the optional CS sentence. -/
set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NF.Semantics
assert_not_imported OpenTuring.Theory.NF.Graphs OpenTuring.Theory.NF.Definability
assert_not_imported OpenTuring.Theory.NF.Closure OpenTuring.Theory.NF.RelationImage
assert_not_imported OpenTuring.SetTheory.Cantorian.Sentence OpenTuring.SetTheory.Cantorian.Extension
assert_not_imported OpenTuring.Theory.NF.CantorianSets OpenTuring.Theory.NFU.Infinity

open OpenTuring.Theory
open OpenTuring.SetTheory.Membership

variable {V : Type u} [Nonempty V] {S : V → Prop} {E R : V → V → Prop}
variable (model : NFU.SetModel S E)

example (n : Nat) {a b : V} (h : model.raiseObject n a = model.raiseObject n b) : a = b :=
  model.raiseObject_injective n h

example (a : V) :
    Equinumerous E (model.singletons (model.powerset a)) (model.powerset (model.singletons a)) :=
  model.singletons_powerset_exchange a

include model in
example (relation : NF.Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    (seed : V) : ∃ closure, S closure ∧ Generated E R seed closure :=
  model.generated_exists relation seed
