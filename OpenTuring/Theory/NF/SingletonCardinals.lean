module
public import OpenTuring.Theory.NF.CardinalOperations
public import OpenTuring.Theory.NF.Injections
public import OpenTuring.SetTheory.Graphs.SingletonLifting

/-! Pure NF supplies the shared singleton-cardinal construction interface.
The graph proofs are also used by weak-extensional theories. -/
@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.Logic.FirstOrder.Internal
variable {V : Type u} {E : V → V → Prop}

namespace SetModel
variable (model : SetModel E)

noncomputable def singletonGraphs : SingletonGraphs E where
  toHomogeneousGraphs := model.homogeneousGraphs
  singletons := model.singletons
  singletons_spec := model.singletons_spec
  pair_unique := pair_unique model.extensional
  set_exists := fun defined => defined.set_exists model

end SetModel
end OpenTuring.Theory.NF
