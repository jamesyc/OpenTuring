module
public import OpenTuring.Theory.NFU.FixedInfinity
public import OpenTuring.Theory.NFU.GraphStableFixed

/-! Optional pointwise fixedness of the internally generated naturals. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

namespace GraphNaturalCollection
variable {model} {zero source : V} (naturals : model.GraphNaturalCollection zero source)
include naturals

theorem fixed (cs : OpenTuring.SetTheory.Cantorian.Axiom E) :
    ∀ x, E x source → model.GraphFixed x :=
  model.graph_stable_fixed cs naturals.contained naturals.stable naturals.transitive

end GraphNaturalCollection

end OpenTuring.Theory.NFU.SetModel
