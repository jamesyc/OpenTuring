module
import OpenTuring.Theory.NF.FiniteCardinal.Peano

/-! Pure-NF finite-cardinal constructions remain independent of CS and charts. -/
set_option warningAsError true

assert_not_imported OpenTuring.SetTheory.Cantorian.Basic OpenTuring.SetTheory.Cantorian.Sentence
assert_not_imported OpenTuring.Theory.NF.CantorianSets OpenTuring.Theory.NF.Applicative
assert_not_imported OpenTuring.Theory.ZF.Axioms Foundation.FirstOrder.Arithmetic.Basic

open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.FiniteCardinal
open OpenTuring.Theory.NF

example {V : Type u} {E : V → V → Prop} (model : SetModel E) :
    ∃ empty zero domain, Empty E empty ∧ Pair E empty empty zero ∧ NaturalClasses E zero domain :=
  model.finiteCardinal_exists

example {V : Type u} {E : V → V → Prop} (model : SetModel E)
    {empty zero domain a b : V} (emptySpec : Empty E empty)
    (zeroSpec : Pair E empty empty zero) (natural : NaturalClasses E zero domain)
    (finite : Finite E domain a) (subset : Subset E b a) : Finite E domain b :=
  model.finite_subset emptySpec zeroSpec natural finite subset

example {V : Type u} {E : V → V → Prop} (model : SetModel E)
    {empty zero domain n m a : V} (emptySpec : Empty E empty)
    (zeroSpec : Pair E empty empty zero) (natural : NaturalClasses E zero domain)
    (hn : E n domain) (hm : E m domain) (ha : E a n) (hb : E a m) : n = m :=
  model.natural_disjoint emptySpec zeroSpec natural hn hm ha hb

-- The Infinity premise remains visible in the theorem's ordinary arguments.
example {V : Type u} {E : V → V → Prop} (model : SetModel E)
    {empty zero domain universalSet : V} (emptySpec : Empty E empty)
    (zeroSpec : Pair E empty empty zero) (natural : NaturalClasses E zero domain)
    (universal : ∀ x, E x universalSet) (infinite : ¬Finite E domain universalSet) :
    ∃ graph, Injection E universalSet universalSet graph ∧ ∀ x, ¬At E graph x zero :=
  model.universe_shift_of_infinity emptySpec zeroSpec natural universal infinite

#print axioms OpenTuring.Theory.NF.SetModel.finiteCardinal_exists
#print axioms OpenTuring.Theory.NF.SetModel.finite_subset
#print axioms OpenTuring.Theory.NF.SetModel.natural_remove
#print axioms OpenTuring.Theory.NF.SetModel.natural_disjoint
#print axioms OpenTuring.Theory.NF.SetModel.universe_shift_of_infinity
