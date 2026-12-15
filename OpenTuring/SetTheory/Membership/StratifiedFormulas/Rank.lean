module
public import OpenTuring.Logic.StratifiedDefinitions.Relations
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.Graphs
public import OpenTuring.SetTheory.Membership.RankComparison

/-! Stratification witnesses for the least represented rank comparison.
The relation argument is homogeneous; candidate comparison graphs are three
types above their endpoints. -/
@[expose] public section
namespace OpenTuring.Theory.NF.Definable
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
variable {V : Type u} {E R : V → V → Prop} [Nonempty V]

/-- Predecessor matching with an explicitly represented comparison graph. -/
theorem rankRule_graph
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    {n : Nat} {types : Fin n → Int} (graph x y : Fin n)
    (same : types x = types y) (next : types graph = types x + 3) :
    Definable E types (fun args => RankRule R (At E (args graph)) (args x) (args y)) := by
  let outer : Fin (n+1) → Int := Fin.cases (types x) types
  let inner : Fin (n+2) → Int := Fin.cases (types x) outer
  have target : Definable E inner (fun args => R (args 0) (args y.succ.succ)) :=
    relation.binaryRelation 0 y.succ.succ (by exact same)
  have bridge : Definable E inner
      (fun args => At E (args graph.succ.succ) (args (0 : Fin (n+1)).succ) (args 0)) :=
    Definable.graphAt graph.succ.succ (0 : Fin (n+1)).succ 0 rfl (by exact next)
  have source : Definable E outer (fun args => R (args 0) (args x.succ)) :=
    relation.binaryRelation 0 x.succ rfl
  exact (source.imp (target.and bridge).ex_first).all_first

theorem rankClosed
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1))) :
    Definable E (fun _ : Fin 1 => 3) (fun args => RankClosed E R (args 0)) := by
  let types : Fin 3 → Int := Fin.cases 0 (Fin.cases 0 (fun _ => 3))
  have matching : Definable E types
      (fun args => RankRule R (At E (args 2)) (args 1) (args 0)) :=
    rankRule_graph relation 2 1 0 rfl rfl
  have member : Definable E types (fun args => At E (args 2) (args 1) (args 0)) :=
    Definable.graphAt 2 1 0 rfl rfl
  exact (matching.imp member).all_first.all_first

theorem rankLe
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1))) :
    Definable E (fun _ : Fin 2 => 0) (fun args => RankLe E R (args 0) (args 1)) := by
  let types : Fin 3 → Int := Fin.cases 3 (fun _ => 0)
  have closed : Definable E types (fun args => RankClosed E R (args 0)) :=
    (rankClosed relation).rename types (fun _ => 0) (by intro i; rfl)
  have member : Definable E types (fun args => At E (args 0) (args 1) (args 2)) :=
    Definable.graphAt 0 1 2 rfl rfl
  exact (closed.imp member).all_first

omit [Nonempty V] in
theorem rankRule
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    {Q : V → V → Prop}
    (comparison : Definable E (fun _ : Fin 2 => 0) (fun args => Q (args 0) (args 1))) :
    Definable E (fun _ : Fin 2 => 0) (fun args => RankRule R Q (args 0) (args 1)) := by
  have target : Definable E (fun _ : Fin 4 => 0) (fun args => R (args 0) (args 3)) :=
    relation.binaryRelation 0 3 rfl
  have bridge : Definable E (fun _ : Fin 4 => 0) (fun args => Q (args 1) (args 0)) :=
    comparison.binaryRelation 1 0 rfl
  have source : Definable E (fun _ : Fin 3 => 0) (fun args => R (args 0) (args 1)) :=
    relation.binaryRelation 0 1 rfl
  exact (source.imp (target.and bridge).ex_first).all_first

theorem rankLt
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1))) :
    Definable E (fun _ : Fin 2 => 0) (fun args => RankLt E R (args 0) (args 1)) :=
  ((relation.binaryRelation (types := fun _ : Fin 3 => 0) 0 2 rfl).and
    ((rankLe relation).binaryRelation 1 0 rfl)).ex_first

end OpenTuring.Theory.NF.Definable
