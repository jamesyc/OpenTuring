module
import OpenTuring.Logic.StratifiedDefinitions

/-! Finite variable and parameter bookkeeping requires only membership syntax. -/
set_option warningAsError true
assert_not_imported OpenTuring.Logic.StratificationCertificate
assert_not_imported OpenTuring.SetTheory.Membership.GraphFormulas
assert_not_imported OpenTuring.SetTheory.Membership.StratifiedFormulas.Graphs
  OpenTuring.SetTheory.Membership.StratifiedFormulas.Types
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Semantics

open OpenTuring.Theory.NF

example {V : Type u} {E : V → V → Prop} [Nonempty V] {x : V} :
    Definable E (fun _ : Fin 1 => 0) (fun args => E (args 0) x ∧ args 0 = args 0) :=
  (Definable.mem_parameter 0 x).and (Definable.eq 0 0 rfl)
