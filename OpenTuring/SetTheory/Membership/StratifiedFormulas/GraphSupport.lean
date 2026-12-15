module

public import OpenTuring.SetTheory.Membership.StratifiedFormulas.Graphs
public import OpenTuring.SetTheory.Membership.GraphExtension

/-! The finite-vertex support predicate is stratified at the usual graph
and vertex-set levels. -/
@[expose] public section
namespace OpenTuring.Theory.NF.Definable
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
variable {V : Type u} {E : V → V → Prop} [Nonempty V]

theorem graphSupported {n : Nat} {types : Fin n → Int} (graph vertices : Fin n)
    (level : types graph = types vertices + 2) :
    Definable E types (fun args => GraphSupported E (args graph) (args vertices)) := by
  let t := types vertices - 1
  let inner : Fin (n+2) → Int := Fin.cases t (Fin.cases t types)
  let x : Fin (n+2) := (0 : Fin (n+1)).succ
  have edge : Definable E inner
      (fun args => At E (args graph.succ.succ) (args x) (args 0)) :=
    graphAt graph.succ.succ x 0 rfl (by
      change types graph = (types vertices - 1) + 3
      omega)
  have first : Definable E inner (fun args => E (args x) (args vertices.succ.succ)) :=
    mem x vertices.succ.succ (by change (types vertices - 1) + 1 = types vertices; omega)
  have second : Definable E inner (fun args => E (args 0) (args vertices.succ.succ)) :=
    mem 0 vertices.succ.succ (by change (types vertices - 1) + 1 = types vertices; omega)
  exact (edge.imp (first.and second)).all_first.all_first

end OpenTuring.Theory.NF.Definable
