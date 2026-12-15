module
public import OpenTuring.Theory.NF.FiniteCardinal.Peano
public import OpenTuring.Theory.NF.FunctionChart
public import OpenTuring.Theory.NF.Infinity

/-! The full functional chart of a pure NF model. The explicit intermediate
construction from Infinity is retained for reuse; the final theorem derives
Infinity from the NF axioms. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.FiniteCardinal

variable {V : Type u} {E : V → V → Prop}

theorem SetModel.extensionalChart_of_infinity (model : SetModel E)
    {empty zero domain universalSet : V}
    (emptySpec : Empty E empty) (zeroSpec : Pair E empty empty zero)
    (natural : NaturalClasses E zero domain) (universal : ∀ x, E x universalSet)
    (infinite : ¬Finite E domain universalSet) :
    ∃ app : V → V → V, Nonempty (ExtensionalChart E app) := by
  obtain ⟨graph, injection, omitted⟩ := model.universe_shift_of_infinity
    emptySpec zeroSpec natural universal infinite
  exact model.extensionalChart_of_universeInjection universal injection omitted

/-- Every pure NF model has the typed extensional applicative chart. The
finite-cardinal development, Infinity proof, homogeneous pair construction,
and set of total function graphs are all derived from the model axioms. -/
theorem SetModel.extensionalChart_exists (model : SetModel E) :
    ∃ app : V → V → V, Nonempty (ExtensionalChart E app) := by
  obtain ⟨empty, zero, domain, emptySpec, zeroSpec, natural⟩ := model.finiteCardinal_exists
  obtain ⟨universalSet, universal⟩ := model.universal_exists
  exact model.extensionalChart_of_infinity emptySpec zeroSpec natural universal
    (model.universal_not_finite emptySpec zeroSpec natural universal)

end OpenTuring.Theory.NF
