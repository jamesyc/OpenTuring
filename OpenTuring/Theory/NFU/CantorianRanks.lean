module
public import OpenTuring.Theory.NFU.GraphProjection
public import OpenTuring.Theory.NFU.GraphStableFixed

/-! The optional Cantorian adapter discharges stable fixedness by the proved
finite singleton-cycle bridge. Rank initiality and projection below require
only the core NFU model and the ordinary full CS axiom. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Cantorian
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E R : V → V → Prop} [Nonempty V]
variable (model : SetModel S E) (cs : Axiom E)
include cs

theorem graphRank_initial {x y : V} (fixedX : model.GraphFixed x)
    (typeY : model.IsGraphType y) (rank : model.GraphRankLe y x) : model.GraphFixed y :=
  model.graphRank_initial_of_stableFixed
    (fun source => model.graph_stable_fixed cs (source := source)) fixedX typeY rank

theorem graphRankInitial_stability {source : V}
    (contained : ∀x, E x source → model.IsGraphType x) (initial : model.GraphRankInitial source) :
    (∀x, model.GraphFixed x → E x source) ↔ ¬model.GraphStable source :=
  model.graph_initial_stability (fun source => model.graph_stable_fixed cs (source := source)) contained initial

theorem graph_projection
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1))) :
    ∃projection, S projection ∧ ∀c, model.GraphFixed c →
      (E c projection ↔ ∃y, model.GraphFixed y ∧ R y c) :=
  model.graph_projection_of_stableFixed
    (fun source => model.graph_stable_fixed cs (source := source)) relation

end OpenTuring.Theory.NFU.SetModel
