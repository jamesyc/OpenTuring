module
import OpenTuring.SetTheory.Membership.DefinableGraphs

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.Axioms OpenTuring.Logic.Membership.Soundness
  OpenTuring.SetTheory.BinaryHistory OpenTuring.Machine.Binary

open OpenTuring.Logic.FirstOrder OpenTuring.SetTheory.Arithmetic OpenTuring.SetTheory.Membership

example {V : Type u} {E P : V → V → Prop}
    (extensional : Internal.Extensional E) (pairs : Pairing E)
    (replacement : Replacement E (PureBinary E)) (defined : PureBinary E P)
    (functional : ∀ x y z, P x y → P x z → y = z) (domain : V)
    (total : ∀ x, E x domain → ∃ y, P x y) :
    ∃ graph, FunctionOn E graph domain ∧ ∀ x y, At E graph x y ↔ E x domain ∧ P x y :=
  graph_of_definable extensional pairs replacement defined domain (fun x _ => functional x) total

open OpenTuring.Logic.Membership

example {V : Type u} {E P : V → V → Prop} {n : Nat}
    (formula : ScopedFormula (n+2)) (parameters : Nat → V)
    (meaning : ∀ x y, eval E formula.formula (pushValue (pushValue parameters y) x) ↔ P x y) :
    PureBinary E P :=
  PureBinary.of_scoped formula parameters meaning
