module
public import OpenTuring.Theory.NFU.GraphOverspill

/-! Fixed bounded traces via Cantorian rank initiality. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Cantorian
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E) (cs : Axiom E)
include cs

theorem graph_bounded_trace {P : V → Prop}
    (defined : Definable E (fun _ : Fin 1 => 0) (fun args => P (args 0)))
    {bound : V} (fixedBound : model.GraphFixed bound) :
    ∃witness, model.GraphFixed witness ∧ ∀x,
      model.IsGraphType x → model.GraphRankLt x bound →
        (model.GraphMembership x witness ↔ P x) := by
  have below : Definable E (fun _ : Fin 1 => 0)
      (fun args => model.GraphRankLt (args 0) bound) :=
    (model.graphRankLt_defined (types := fun _ : Fin 2 => 0) 1 0 rfl).fix_first bound
  obtain ⟨source,_,spec⟩ := model.set_exists
    (P := fun x => model.IsGraphType x ∧ model.GraphRankLt x bound ∧ P x)
    ((model.isGraphType_defined _ 0).and (below.and defined))
  have fixed : ∀x, E x source → model.GraphFixed x := by
    intro x member
    obtain ⟨typeX,rank,_⟩ := (spec x).mp member
    exact model.graphRank_initial cs fixedBound typeX (model.graphRank_le_of_lt rank)
  obtain ⟨witness,fixedWitness,members⟩ := model.graph_glue_fixed fixed
  refine ⟨witness,fixedWitness,?_⟩
  intro x typeX rank
  exact (members x).trans ((spec x).trans
    ⟨fun h => h.2.2,fun property => ⟨typeX,rank,property⟩⟩)

end OpenTuring.Theory.NFU.SetModel
