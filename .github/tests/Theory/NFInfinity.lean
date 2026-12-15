module
import OpenTuring.Theory.NF.FiniteCardinal.Chart

/-! Pure NF derives both Infinity and the full typed applicative chart. -/
set_option warningAsError true

assert_not_imported OpenTuring.SetTheory.Cantorian.Sentence OpenTuring.SetTheory.Cantorian.Extension
assert_not_imported OpenTuring.Theory.NF.CantorianSets OpenTuring.Theory.ZF.Axioms
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic

open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.FiniteCardinal
open OpenTuring.Theory.NF

example {V : Type u} {E : V → V → Prop} (model : SetModel E)
    {empty zero domain universalSet : V} (emptySpec : Empty E empty)
    (zeroSpec : Pair E empty empty zero) (natural : NaturalClasses E zero domain)
    (universal : ∀ x, E x universalSet) : ¬Finite E domain universalSet :=
  model.universal_not_finite emptySpec zeroSpec natural universal

example {V : Type u} {E : V → V → Prop} (model : SetModel E) :
    ∃ app : V → V → V, Nonempty (ExtensionalChart E app) :=
  model.extensionalChart_exists

#print axioms OpenTuring.Theory.NF.SetModel.universal_not_finite
#print axioms OpenTuring.Theory.NF.SetModel.extensionalChart_exists
