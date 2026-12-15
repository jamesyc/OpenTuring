module
public import OpenTuring.Theory.NFU.CardinalOperations
public import OpenTuring.SetTheory.Graphs.SingletonLifting

/-! NFU supplies the shared singleton lifting and cancellation construction.
Pair uniqueness is proved only for objects whose pair specification makes
them sets. Urelements are never identified by empty membership. -/
@[expose] public section
namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Membership
open NF (SingletonGraphs)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]

namespace SetModel
variable (model : SetModel S E)

noncomputable def singletonGraphs : SingletonGraphs E where
  toHomogeneousGraphs := model.homogeneousGraphs
  singletons := model.singletons
  singletons_spec := model.singletons_spec
  pair_unique := model.pair_unique
  set_exists := fun defined => by
    obtain ⟨a, _, spec⟩ := model.set_exists defined
    exact ⟨a, spec⟩

end SetModel
end OpenTuring.Theory.NFU
